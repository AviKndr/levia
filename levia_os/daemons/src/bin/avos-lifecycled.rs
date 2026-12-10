//! `avos-lifecycled`: AvOS 5-tier app lifecycle, App Standby Buckets, Tier-2 leases,
//! Niri focus tracking, and freeze-safe Wayland/clipboard coordination.

use avos_daemons::{
    add_pid_to_cgroup, adpf_close_session, adpf_create_session, adpf_report_actual,
    bind_unix_socket, ensure_cgroup_dir, json_escape, now_unix_ms, pid_alive,
    read_cgroup_events_frozen, unix_request, verify_peer_root, write_proc_timerslack_ns, write_str,
};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::UnixStream;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

const CGROUP_ROOT: &str = "/sys/fs/cgroup";
const AVOS_SLICE: &str = "/sys/fs/cgroup/avos.slice";
const SOCK_PATH: &str = "/run/avos/lifecycled.sock";
const MEMD_SOCK: &str = "/run/avos/memd.sock";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tier {
    Tier0 = 0, // Compositor, audio, system daemons
    Tier1 = 1, // Focused foreground app
    Tier2 = 2, // Active lease (PipeWire audio, SSH, VPN, builds, allowlisted)
    Tier3 = 3, // Unfocused background throttled
    Tier4 = 4, // Frozen / checkpointable
}

impl Tier {
    fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Tier::Tier0),
            1 => Some(Tier::Tier1),
            2 => Some(Tier::Tier2),
            3 => Some(Tier::Tier3),
            4 => Some(Tier::Tier4),
            _ => None,
        }
    }

    fn dir(self) -> String {
        format!("{AVOS_SLICE}/tier-{}", self as u8)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StandbyBucket {
    Active,
    WorkingSet,
    Frequent,
    Rare,
    Restricted,
}

impl StandbyBucket {
    fn from_str(s: &str) -> Option<Self> {
        match s {
            "active" => Some(Self::Active),
            "working_set" | "working" => Some(Self::WorkingSet),
            "frequent" => Some(Self::Frequent),
            "rare" => Some(Self::Rare),
            "restricted" => Some(Self::Restricted),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Active => "active",
            Self::WorkingSet => "working_set",
            Self::Frequent => "frequent",
            Self::Rare => "rare",
            Self::Restricted => "restricted",
        }
    }

    fn cpu_weight(self) -> &'static str {
        match self {
            Self::Active => "100\n",
            Self::WorkingSet => "80\n",
            Self::Frequent => "50\n",
            Self::Rare => "20\n",
            Self::Restricted => "10\n",
        }
    }

    fn cpu_max(self) -> &'static str {
        match self {
            Self::Active => "max 100000\n",
            Self::WorkingSet => "80000 100000\n",
            Self::Frequent => "50000 100000\n",
            Self::Rare => "20000 100000\n",
            Self::Restricted => "10000 100000\n",
        }
    }

    fn uclamp_max(self) -> &'static str {
        match self {
            Self::Active => "max\n",
            Self::WorkingSet => "75\n",
            Self::Frequent => "50\n",
            Self::Rare => "30\n",
            Self::Restricted => "15\n",
        }
    }

    fn timerslack_ns(self) -> u64 {
        match self {
            Self::Active => 50_000,
            Self::WorkingSet => 10_000_000,
            Self::Frequent => 50_000_000,
            Self::Rare => 150_000_000,
            Self::Restricted => 250_000_000,
        }
    }
}

#[derive(Clone, Debug)]
struct AppEntry {
    name: String,
    pid: i32,
    tier: Tier,
    bucket: StandbyBucket,
    frozen: bool,
    last_active_ms: u64,
    leases: BTreeSet<String>,
    wayland_env: Option<(String, String)>, // (XDG_RUNTIME_DIR, WAYLAND_DISPLAY)
}

struct LifecycleState {
    apps: BTreeMap<String, AppEntry>,
    bucket_thresholds_ms: [u64; 4], // working_set, frequent, rare, restricted
    niri_socket: Option<String>,
    runtime_dir: Option<String>,
    wayland_display: Option<String>,
    clipboard_bytes: Vec<u8>,
    clipboard_mime: Option<String>,
    clipboard_snatches: u64,
    doze_mode: String,
}

impl LifecycleState {
    fn new() -> Self {
        Self {
            apps: BTreeMap::new(),
            bucket_thresholds_ms: [120_000, 600_000, 3_600_000, 86_400_000],
            niri_socket: env::var("NIRI_SOCKET").ok(),
            runtime_dir: env::var("XDG_RUNTIME_DIR").ok(),
            wayland_display: env::var("WAYLAND_DISPLAY").ok(),
            clipboard_bytes: Vec::new(),
            clipboard_mime: None,
            clipboard_snatches: 0,
            doze_mode: "ACTIVE".to_string(),
        }
    }

    fn scope_dir(tier: Tier, name: &str) -> String {
        let clean: String = name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
            .collect();
        format!("{}/app-{}", tier.dir(), clean)
    }

    fn init_cgroups(&self) {
        let ctrls = "+cpu +io +memory +pids";
        let _ = ensure_cgroup_dir(CGROUP_ROOT, Some(ctrls));
        let _ = ensure_cgroup_dir(AVOS_SLICE, Some(ctrls));
        for t in [Tier::Tier0, Tier::Tier1, Tier::Tier2, Tier::Tier3, Tier::Tier4] {
            let dir = t.dir();
            let _ = ensure_cgroup_dir(&dir, Some(ctrls));
            match t {
                Tier::Tier0 => {
                    let _ = write_str(&format!("{dir}/cpu.weight"), "1000\n");
                }
                Tier::Tier1 => {
                    let _ = write_str(&format!("{dir}/cpu.weight"), "500\n");
                    let _ = write_str(&format!("{dir}/cpu.max"), "max 100000\n");
                }
                Tier::Tier2 => {
                    let _ = write_str(&format!("{dir}/cpu.weight"), "200\n");
                    let _ = write_str(&format!("{dir}/cpu.max"), "max 100000\n");
                }
                Tier::Tier3 => {
                    let _ = write_str(&format!("{dir}/cpu.weight"), "50\n");
                    let _ = write_str(&format!("{dir}/cpu.max"), "50000 100000\n");
                }
                Tier::Tier4 => {
                    let _ = write_str(&format!("{dir}/cpu.weight"), "10\n");
                    let _ = write_str(&format!("{dir}/cpu.max"), "20000 100000\n");
                }
            }
        }
    }

    fn apply_app_policy(app: &AppEntry) -> String {
        let dir = Self::scope_dir(app.tier, &app.name);
        let _ = ensure_cgroup_dir(&dir, None);
        if pid_alive(app.pid) {
            let _ = add_pid_to_cgroup(&dir, app.pid);
        }
        // Apply cgroup CPU/uclamp controls matching Tier + StandbyBucket
        match app.tier {
            Tier::Tier0 | Tier::Tier1 => {
                let _ = write_str(&format!("{dir}/cpu.weight"), if app.tier == Tier::Tier0 { "1000\n" } else { "500\n" });
                let _ = write_str(&format!("{dir}/cpu.max"), "max 100000\n");
                let _ = write_str(&format!("{dir}/cpu.uclamp.min"), if app.tier == Tier::Tier0 { "50.00\n" } else { "0\n" });
                let _ = write_str(&format!("{dir}/cpu.uclamp.max"), "max\n");
                if pid_alive(app.pid) {
                    write_proc_timerslack_ns(app.pid, 50_000);
                }
            }
            Tier::Tier2 => {
                let _ = write_str(&format!("{dir}/cpu.weight"), "200\n");
                let _ = write_str(&format!("{dir}/cpu.max"), "max 100000\n");
                let _ = write_str(&format!("{dir}/cpu.uclamp.min"), "0\n");
                let _ = write_str(&format!("{dir}/cpu.uclamp.max"), "max\n");
                if pid_alive(app.pid) {
                    write_proc_timerslack_ns(app.pid, 50_000);
                }
            }
            Tier::Tier3 | Tier::Tier4 => {
                let _ = write_str(&format!("{dir}/cpu.weight"), app.bucket.cpu_weight());
                let _ = write_str(&format!("{dir}/cpu.max"), app.bucket.cpu_max());
                let _ = write_str(&format!("{dir}/cpu.uclamp.min"), "0\n");
                let _ = write_str(&format!("{dir}/cpu.uclamp.max"), app.bucket.uclamp_max());
                if pid_alive(app.pid) {
                    write_proc_timerslack_ns(app.pid, app.bucket.timerslack_ns());
                }
            }
        }
        // Always update freeze state explicitly on the app scope
        let _ = write_str(&format!("{dir}/cgroup.freeze"), if app.frozen { "1\n" } else { "0\n" });
        dir
    }

    /// Guard 2: Eager clipboard snatch before freezing a Wayland client so `wl-paste` / `Ctrl+V`
    /// never blocks on a frozen client or causes compositor stalls.
    fn snatch_clipboard(&mut self, env_hint: Option<&(String, String)>) -> bool {
        let rt = env_hint
            .map(|e| e.0.clone())
            .or_else(|| self.runtime_dir.clone())
            .unwrap_or_else(|| "/run/user/1000".to_string());
        let wd = env_hint
            .map(|e| e.1.clone())
            .or_else(|| self.wayland_display.clone())
            .or_else(|| discover_wayland_display(&rt))
            .unwrap_or_else(|| "wayland-1".to_string());
        if !std::path::Path::new(&format!("{rt}/{wd}")).exists() {
            return false;
        }
        let types_out = Command::new("wl-paste")
            .arg("--list-types")
            .env("XDG_RUNTIME_DIR", &rt)
            .env("WAYLAND_DISPLAY", &wd)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .output();
        let mime = match types_out {
            Ok(o) if o.status.success() => {
                let s = String::from_utf8_lossy(&o.stdout);
                s.lines()
                    .find(|l| l.starts_with("text/plain"))
                    .or_else(|| s.lines().next())
                    .map(|l| l.trim().to_string())
            }
            _ => None,
        };
        let paste = Command::new("wl-paste")
            .arg("--no-newline")
            .env("XDG_RUNTIME_DIR", &rt)
            .env("WAYLAND_DISPLAY", &wd)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .output();
        if let Ok(o) = paste {
            if o.status.success() && !o.stdout.is_empty() {
                self.clipboard_bytes = o.stdout;
                self.clipboard_mime = mime;
                // Spawn an unfrozen tier-0 wl-copy owner holding the snatched payload
                // so future pastes are answered immediately by Tier-0!
                let mut cmd = Command::new("wl-copy");
                if let Some(ref m) = self.clipboard_mime {
                    cmd.arg("--type").arg(m);
                }
                cmd.env("XDG_RUNTIME_DIR", &rt)
                    .env("WAYLAND_DISPLAY", &wd)
                    .stdin(Stdio::piped())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null());
                if let Ok(mut child) = cmd.spawn() {
                    if let Some(mut stdin) = child.stdin.take() {
                        let _ = stdin.write_all(&self.clipboard_bytes);
                    }
                    let cpid = child.id() as i32;
                    let _ = add_pid_to_cgroup(&Tier::Tier0.dir(), cpid);
                    // Spawn reaper thread so child doesn't become zombie while daemon runs
                    thread::spawn(move || {
                        let _ = child.wait();
                    });
                    self.clipboard_snatches += 1;
                    return true;
                }
            }
        }
        false
    }

    fn freeze_app(&mut self, name: &str) -> Result<bool, String> {
        let (has_lease, way_hint) = match self.apps.get(name) {
            Some(a) => (!a.leases.is_empty(), a.wayland_env.clone()),
            None => return Err(format!("unknown app '{name}'")),
        };
        if has_lease {
            return Err(format!("app '{name}' holds active Tier-2 lease; refusing freeze"));
        }
        let _ = self.snatch_clipboard(way_hint.as_ref());
        let old_dir = {
            let a = self.apps.get(name).unwrap();
            Self::scope_dir(a.tier, &a.name)
        };
        let scope = {
            let a = self.apps.get_mut(name).unwrap();
            a.tier = Tier::Tier4;
            a.frozen = true;
            Self::apply_app_policy(a)
        };
        if old_dir != scope {
            let _ = fs::remove_dir(&old_dir);
        }
        // Wait briefly (up to 1s) for cgroup.events frozen=1 convergence
        for _ in 0..50 {
            if read_cgroup_events_frozen(&scope) {
                return Ok(true);
            }
            thread::sleep(Duration::from_millis(20));
        }
        Ok(read_cgroup_events_frozen(&scope))
    }

    fn thaw_app(&mut self, name: &str, target_tier: Tier) -> Result<(), String> {
        let (was_frozen, old_dir) = match self.apps.get(name) {
            Some(a) => (a.frozen, Self::scope_dir(a.tier, &a.name)),
            None => return Err(format!("unknown app '{name}'")),
        };
        // Tell memd to restore if checkpointed on disk (best-effort)
        let _ = unix_request(MEMD_SOCK, &format!("restore_if_needed {name}"));
        let scope = {
            let a = self.apps.get_mut(name).unwrap();
            let eff_tier = if !a.leases.is_empty() && target_tier > Tier::Tier2 {
                Tier::Tier2
            } else {
                target_tier
            };
            a.tier = eff_tier;
            a.frozen = false;
            if eff_tier <= Tier::Tier1 {
                a.bucket = StandbyBucket::Active;
                a.last_active_ms = now_unix_ms();
            }
            Self::apply_app_policy(a)
        };
        let _ = was_frozen;
        if old_dir != scope {
            let _ = write_str(&format!("{old_dir}/cgroup.freeze"), "0\n");
            let _ = fs::remove_dir(&old_dir);
        }
        Ok(())
    }

    fn refresh_decay(&mut self) {
        let now = now_unix_ms();
        let thr = self.bucket_thresholds_ms;
        let names: Vec<String> = self.apps.keys().cloned().collect();
        for name in names {
            if let Some(a) = self.apps.get_mut(&name) {
                if !pid_alive(a.pid) {
                    continue;
                }
                if a.tier <= Tier::Tier1 {
                    a.last_active_ms = now;
                    continue;
                }
                let age = now.saturating_sub(a.last_active_ms);
                let target_bucket = if age >= thr[3] {
                    StandbyBucket::Restricted
                } else if age >= thr[2] {
                    StandbyBucket::Rare
                } else if age >= thr[1] {
                    StandbyBucket::Frequent
                } else if age >= thr[0] {
                    StandbyBucket::WorkingSet
                } else {
                    StandbyBucket::Active
                };
                if target_bucket != a.bucket {
                    a.bucket = target_bucket;
                }
            }
            if let Some(a) = self.apps.get(&name).cloned() {
                let _ = Self::apply_app_policy(&a);
            }
        }
    }
}

fn discover_wayland_display(rt: &str) -> Option<String> {
    if let Ok(rd) = fs::read_dir(rt) {
        for ent in rd.flatten() {
            let nm = ent.file_name().to_string_lossy().to_string();
            if nm.starts_with("wayland-") && !nm.ends_with(".lock") {
                return Some(nm);
            }
        }
    }
    None
}

/// Best-effort discovery of PipeWire active audio stream PIDs (`pw-dump` / `wpctl`) -> Tier-2 leases.
fn poll_system_leases(state: &Arc<Mutex<LifecycleState>>) {
    loop {
        thread::sleep(Duration::from_secs(2));
        let mut audio_pids: BTreeSet<i32> = BTreeSet::new();
        if let Ok(out) = Command::new("wpctl")
            .arg("status")
            .env("XDG_RUNTIME_DIR", "/run/user/1000")
            .output()
        {
            let txt = String::from_utf8_lossy(&out.stdout);
            if txt.contains("[active]") || txt.contains("running") {
                // Any client holding active stream stays protected if registered
                if let Ok(pw) = Command::new("fuser").arg("/dev/snd/pcmC0D0p").output() {
                    let s = String::from_utf8_lossy(&pw.stdout);
                    for tok in s.split_whitespace() {
                        if let Ok(p) = tok.trim_end_matches(|c: char| !c.is_ascii_digit()).parse::<i32>() {
                            audio_pids.insert(p);
                        }
                    }
                }
            }
        }
        let mut st = state.lock().unwrap();
        let names: Vec<String> = st.apps.keys().cloned().collect();
        for name in names {
            let pid = st.apps.get(&name).map(|a| a.pid).unwrap_or(-1);
            if pid > 0 && audio_pids.contains(&pid) {
                if let Some(a) = st.apps.get_mut(&name) {
                    a.leases.insert("audio".to_string());
                    if a.tier > Tier::Tier2 || a.frozen {
                        a.tier = Tier::Tier2;
                        a.frozen = false;
                    }
                }
                if let Some(a) = st.apps.get(&name).cloned() {
                    LifecycleState::apply_app_policy(&a);
                }
            }
        }
        st.refresh_decay();
    }
}

fn handle_cmd(state: &Arc<Mutex<LifecycleState>>, line: &str) -> String {
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.is_empty() {
        return r#"{"ok":false,"err":"empty command"}"#.to_string();
    }
    match parts[0] {
        "ping" => r#"{"ok":true,"pong":"lifecycled"}"#.to_string(),
        "status" => {
            let st = state.lock().unwrap();
            let mut apps_json = String::from("[");
            for (i, a) in st.apps.values().enumerate() {
                if i > 0 {
                    apps_json.push(',');
                }
                let scope = LifecycleState::scope_dir(a.tier, &a.name);
                let ev_frozen = read_cgroup_events_frozen(&scope);
                let leases_s: Vec<&str> = a.leases.iter().map(|s| s.as_str()).collect();
                apps_json.push_str(&format!(
                    r#"{{"name":"{}","pid":{},"tier":{},"bucket":"{}","frozen":{},"cgroup_events_frozen":{},"leases":"{}"}}"#,
                    json_escape(&a.name),
                    a.pid,
                    a.tier as u8,
                    a.bucket.as_str(),
                    a.frozen,
                    ev_frozen,
                    json_escape(&leases_s.join(","))
                ));
            }
            apps_json.push(']');
            format!(
                r#"{{"ok":true,"doze_mode":"{}","clipboard_snatches":{},"clipboard_len":{},"apps":{}}}"#,
                json_escape(&st.doze_mode),
                st.clipboard_snatches,
                st.clipboard_bytes.len(),
                apps_json
            )
        }
        "register" if parts.len() >= 3 => {
            let name = parts[1].to_string();
            let pid: i32 = match parts[2].parse() {
                Ok(p) if p > 0 => p,
                _ => return r#"{"ok":false,"err":"bad pid"}"#.to_string(),
            };
            let tier = if parts.len() >= 4 {
                Tier::from_u8(parts[3].parse().unwrap_or(1)).unwrap_or(Tier::Tier1)
            } else {
                Tier::Tier1
            };
            let rt = parts.get(4).map(|s| s.to_string()).unwrap_or_else(|| "/run/user/1000".to_string());
            let wd = parts.get(5).map(|s| s.to_string()).or_else(|| discover_wayland_display(&rt));
            let way = wd.map(|w| (rt, w));
            let mut st = state.lock().unwrap();
            let entry = AppEntry {
                name: name.clone(),
                pid,
                tier,
                bucket: StandbyBucket::Active,
                frozen: tier == Tier::Tier4,
                last_active_ms: now_unix_ms(),
                leases: BTreeSet::new(),
                wayland_env: way,
            };
            let scope = LifecycleState::apply_app_policy(&entry);
            st.apps.insert(name.clone(), entry);
            format!(r#"{{"ok":true,"app":"{}","scope":"{}"}}"#, json_escape(&name), json_escape(&scope))
        }
        "unregister" if parts.len() >= 2 => {
            let mut st = state.lock().unwrap();
            if let Some(a) = st.apps.remove(parts[1]) {
                let scope = LifecycleState::scope_dir(a.tier, &a.name);
                let _ = write_str(&format!("{scope}/cgroup.freeze"), "0\n");
                let _ = fs::remove_dir(&scope);
            }
            r#"{"ok":true}"#.to_string()
        }
        "focus" if parts.len() >= 2 => {
            let mut st = state.lock().unwrap();
            match st.thaw_app(parts[1], Tier::Tier1) {
                Ok(()) => format!(r#"{{"ok":true,"focused":"{}"}}"#, json_escape(parts[1])),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "demote" if parts.len() >= 3 => {
            let tier = match parts[2].parse::<u8>().ok().and_then(Tier::from_u8) {
                Some(t) => t,
                None => return r#"{"ok":false,"err":"bad tier"}"#.to_string(),
            };
            let mut st = state.lock().unwrap();
            if tier == Tier::Tier4 {
                match st.freeze_app(parts[1]) {
                    Ok(conv) => format!(r#"{{"ok":true,"tier":4,"frozen":{conv}}}"#),
                    Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
                }
            } else {
                match st.thaw_app(parts[1], tier) {
                    Ok(()) => format!(r#"{{"ok":true,"tier":{}}}"#, tier as u8),
                    Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
                }
            }
        }
        "freeze" if parts.len() >= 2 => {
            let mut st = state.lock().unwrap();
            match st.freeze_app(parts[1]) {
                Ok(conv) => format!(r#"{{"ok":true,"frozen":{conv}}}"#),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "thaw" if parts.len() >= 2 => {
            let tier = parts.get(2).and_then(|s| s.parse::<u8>().ok()).and_then(Tier::from_u8).unwrap_or(Tier::Tier1);
            let mut st = state.lock().unwrap();
            match st.thaw_app(parts[1], tier) {
                Ok(()) => format!(r#"{{"ok":true,"tier":{}}}"#, tier as u8),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "freeze_tier3" => {
            let mut st = state.lock().unwrap();
            let t3: Vec<String> = st
                .apps
                .values()
                .filter(|a| a.tier == Tier::Tier3 && a.leases.is_empty())
                .map(|a| a.name.clone())
                .collect();
            let mut count = 0usize;
            for name in t3 {
                if st.freeze_app(&name).is_ok() {
                    count += 1;
                }
            }
            format!(r#"{{"ok":true,"frozen_count":{count}}}"#)
        }
        "thaw_tier3" => {
            let mut st = state.lock().unwrap();
            let t4: Vec<String> = st
                .apps
                .values()
                .filter(|a| a.tier == Tier::Tier4 && a.frozen)
                .map(|a| a.name.clone())
                .collect();
            let mut count = 0usize;
            for name in t4 {
                if st.thaw_app(&name, Tier::Tier3).is_ok() {
                    count += 1;
                }
            }
            format!(r#"{{"ok":true,"thawed_count":{count}}}"#)
        }
        "set_bucket" if parts.len() >= 3 => {
            let b = match StandbyBucket::from_str(parts[2]) {
                Some(b) => b,
                None => return r#"{"ok":false,"err":"bad bucket"}"#.to_string(),
            };
            let mut st = state.lock().unwrap();
            if let Some(a) = st.apps.get_mut(parts[1]) {
                a.bucket = b;
            } else {
                return r#"{"ok":false,"err":"unknown app"}"#.to_string();
            }
            let a = st.apps.get(parts[1]).unwrap().clone();
            let _ = LifecycleState::apply_app_policy(&a);
            format!(r#"{{"ok":true,"bucket":"{}"}}"#, b.as_str())
        }
        "set_bucket_thresholds" if parts.len() >= 5 => {
            let mut st = state.lock().unwrap();
            for i in 0..4 {
                if let Ok(v) = parts[i + 1].parse::<u64>() {
                    st.bucket_thresholds_ms[i] = v;
                }
            }
            st.refresh_decay();
            r#"{"ok":true}"#.to_string()
        }
        "tick_decay" => {
            let mut st = state.lock().unwrap();
            st.refresh_decay();
            r#"{"ok":true}"#.to_string()
        }
        "acquire_lease" if parts.len() >= 3 => {
            let reason = parts[2].to_string();
            let mut st = state.lock().unwrap();
            if let Some(a) = st.apps.get_mut(parts[1]) {
                a.leases.insert(reason.clone());
                if a.tier > Tier::Tier2 || a.frozen {
                    a.tier = Tier::Tier2;
                    a.frozen = false;
                }
            } else {
                return r#"{"ok":false,"err":"unknown app"}"#.to_string();
            }
            let a = st.apps.get(parts[1]).unwrap().clone();
            let _ = LifecycleState::apply_app_policy(&a);
            format!(r#"{{"ok":true,"lease":"{}"}}"#, json_escape(&reason))
        }
        "release_lease" if parts.len() >= 3 => {
            let mut st = state.lock().unwrap();
            if let Some(a) = st.apps.get_mut(parts[1]) {
                a.leases.remove(parts[2]);
                if a.leases.is_empty() && a.tier == Tier::Tier2 {
                    a.tier = Tier::Tier3;
                }
            } else {
                return r#"{"ok":false,"err":"unknown app"}"#.to_string();
            }
            let a = st.apps.get(parts[1]).unwrap().clone();
            let _ = LifecycleState::apply_app_policy(&a);
            r#"{"ok":true}"#.to_string()
        }
        "snatch_clipboard" => {
            let rt = parts.get(1).map(|s| s.to_string());
            let wd = parts.get(2).map(|s| s.to_string());
            let hint = match (rt, wd) {
                (Some(r), Some(w)) => Some((r, w)),
                _ => None,
            };
            let mut st = state.lock().unwrap();
            let ok = st.snatch_clipboard(hint.as_ref());
            format!(
                r#"{{"ok":{},"snatches":{},"bytes":{},"mime":"{}"}}"#,
                ok,
                st.clipboard_snatches,
                st.clipboard_bytes.len(),
                json_escape(st.clipboard_mime.as_deref().unwrap_or(""))
            )
        }
        "set_doze_mode" if parts.len() >= 2 => {
            let mut st = state.lock().unwrap();
            st.doze_mode = parts[1].to_string();
            r#"{"ok":true}"#.to_string()
        }
        "adpf_create" | "ADPF_CREATE" if parts.len() >= 4 => {
            let Ok(id) = parts[1].parse::<u32>() else { return r#"{"ok":false,"err":"bad id"}"#.to_string(); };
            let Ok(tgt) = parts[2].parse::<u64>() else { return r#"{"ok":false,"err":"bad target_ns"}"#.to_string(); };
            let tids: Vec<i32> = parts[3..].iter().filter_map(|p| p.parse::<i32>().ok()).collect();
            match adpf_create_session(id, tgt, &tids) {
                Ok(()) => r#"{"ok":true}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
            }
        }
        "adpf_actual" | "ADPF_ACTUAL" if parts.len() >= 3 => {
            let Ok(id) = parts[1].parse::<u32>() else { return r#"{"ok":false,"err":"bad id"}"#.to_string(); };
            let Ok(act) = parts[2].parse::<u64>() else { return r#"{"ok":false,"err":"bad actual_ns"}"#.to_string(); };
            match adpf_report_actual(id, act) {
                Ok(()) => r#"{"ok":true}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
            }
        }
        "adpf_close" | "ADPF_CLOSE" if parts.len() >= 2 => {
            let Ok(id) = parts[1].parse::<u32>() else { return r#"{"ok":false,"err":"bad id"}"#.to_string(); };
            match adpf_close_session(id) {
                Ok(()) => r#"{"ok":true}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
            }
        }
        _ => format!(r#"{{"ok":false,"err":"unknown command {}"}}"#, json_escape(parts[0])),
    }
}

fn handle_client(state: Arc<Mutex<LifecycleState>>, mut stream: UnixStream) {
    if verify_peer_root(&stream).is_err() {
        let _ = stream.write_all(b"{\"ok\":false,\"err\":\"permission denied\"}\n");
        let _ = stream.flush();
        return;
    }
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut line = String::new();
    while let Ok(n) = reader.read_line(&mut line) {
        if n == 0 {
            break;
        }
        let resp = handle_cmd(&state, &line);
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.write_all(b"\n");
        let _ = stream.flush();
        line.clear();
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() > 1 && args[1] != "serve" {
        let cmd = args[1..].join(" ");
        match unix_request(SOCK_PATH, &cmd) {
            Ok(resp) => {
                println!("{resp}");
                return;
            }
            Err(e) => {
                eprintln!("avos-lifecycled ipc error: {e}");
                std::process::exit(1);
            }
        }
    }

    let state = Arc::new(Mutex::new(LifecycleState::new()));
    state.lock().unwrap().init_cgroups();
    // Put ourselves in tier-0
    let _ = add_pid_to_cgroup(&Tier::Tier0.dir(), std::process::id() as i32);

    let bg_state = Arc::clone(&state);
    thread::spawn(move || poll_system_leases(&bg_state));

    let listener = bind_unix_socket(SOCK_PATH).expect("bind /run/avos/lifecycled.sock");
    eprintln!("[avos-lifecycled] listening on {SOCK_PATH}");
    for conn in listener.incoming().flatten() {
        let st = Arc::clone(&state);
        thread::spawn(move || handle_client(st, conn));
    }
}
