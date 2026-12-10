//! `avos-dozed`: AvOS Light Doze, Deep Doze, `SystemSuspend` (`wakeup_count` + `s2idle`),
//! `CLOCK_BOOTTIME_ALARM` + `EPOLLWAKEUP`, UnifiedPush listener, and eBPF `cgroup/skb` network gate.

use avos_daemons::{
    add_pid_to_cgroup, bind_unix_socket, bpf_load_cgroup_skb_gate, bpf_map_create_array,
    bpf_map_lookup_u32, bpf_map_update_u32, bpf_prog_attach_cgroup, close, drain_u64_fd,
    epoll_create1, epoll_ctl, epoll_wait, json_escape, now_unix_ms, read_trimmed, timerfd_create,
    timerfd_settime_rel, unix_request, verify_peer_root, write_proc_timerslack_ns, write_str,
    EpollEvent, BPF_CGROUP_INET_EGRESS, BPF_CGROUP_INET_INGRESS, CLOCK_BOOTTIME_ALARM, EPOLLIN,
    EPOLLWAKEUP, EPOLL_CTL_ADD, TFD_CLOEXEC, TFD_NONBLOCK,
};
use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::io::RawFd;
use std::os::unix::net::UnixStream;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

const SOCK_PATH: &str = "/run/avos/dozed.sock";
const PUSH_SOCK_PATH: &str = "/run/avos/push.sock";
const LIFECYCLED_SOCK: &str = "/run/avos/lifecycled.sock";
const TIER0_DIR: &str = "/sys/fs/cgroup/avos.slice/tier-0";
const TIER3_DIR: &str = "/sys/fs/cgroup/avos.slice/tier-3";
const TIER4_DIR: &str = "/sys/fs/cgroup/avos.slice/tier-4";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DozeMode {
    Active,
    LightDoze,
    LightMaint,
    DeepDoze,
    DeepMaint,
}

impl DozeMode {
    fn as_str(self) -> &'static str {
        match self {
            Self::Active => "ACTIVE",
            Self::LightDoze => "LIGHT_DOZE",
            Self::LightMaint => "LIGHT_MAINT",
            Self::DeepDoze => "DEEP_DOZE",
            Self::DeepMaint => "DEEP_MAINT",
        }
    }
}

struct BpfGate {
    map_fd: RawFd,
    _prog_fd: RawFd,
    attached_cgroups: Vec<String>,
}

impl BpfGate {
    fn try_init() -> Result<Self, String> {
        let map_fd = bpf_map_create_array(4, 4, 1, b"doze_gate")
            .map_err(|e| format!("bpf_map_create: {e}"))?;
        let _ = bpf_map_update_u32(map_fd, 0, 0);
        let prog_fd = bpf_load_cgroup_skb_gate(map_fd)
            .map_err(|e| format!("bpf_prog_load: {e}"))?;
        let mut attached = Vec::new();
        for cg in [TIER3_DIR, TIER4_DIR] {
            let _ = fs::create_dir_all(cg);
            for at in [BPF_CGROUP_INET_INGRESS, BPF_CGROUP_INET_EGRESS] {
                if let Err(e) = bpf_prog_attach_cgroup(cg, prog_fd, at) {
                    return Err(format!("bpf_prog_attach({cg}, {at}): {e}"));
                }
            }
            attached.push(cg.to_string());
        }
        Ok(Self {
            map_fd,
            _prog_fd: prog_fd,
            attached_cgroups: attached,
        })
    }

    fn set_blocked(&self, blocked: bool) -> Result<(), String> {
        bpf_map_update_u32(self.map_fd, 0, if blocked { 1 } else { 0 })
            .map_err(|e| format!("bpf_map_update: {e}"))
    }

    fn is_blocked(&self) -> bool {
        bpf_map_lookup_u32(self.map_fd, 0).unwrap_or(0) != 0
    }
}

struct DozeState {
    mode: DozeMode,
    bpf_gate: Option<BpfGate>,
    bpf_err: Option<String>,
    epfd: RawFd,
    alarm_tfd: RawFd,
    wake_pipe_rd: RawFd,
    wake_pipe_wr: RawFd,
    wake_fd_armed: bool,
    suspend_leases: BTreeSet<String>,
    suspend_attempts: u64,
    suspend_successes: u64,
    suspend_aborts: u64,
    push_wakeups: u64,
    maint_windows: u64,
    last_push_app: Option<String>,
    last_push_latency_ms: u64,
}

unsafe impl Send for DozeState {}

impl DozeState {
    fn new() -> Self {
        let _ = fs::create_dir_all(TIER3_DIR);
        let _ = fs::create_dir_all(TIER4_DIR);

        let epfd = epoll_create1(0).unwrap_or(-1);
        let alarm_tfd = timerfd_create(CLOCK_BOOTTIME_ALARM, TFD_NONBLOCK | TFD_CLOEXEC).unwrap_or(-1);
        if epfd >= 0 && alarm_tfd >= 0 {
            let _ = epoll_ctl(epfd, EPOLL_CTL_ADD, alarm_tfd, EPOLLIN | EPOLLWAKEUP, 1);
        }

        let (wake_pipe_rd, wake_pipe_wr) = match make_pipe() {
            Ok((r, w)) => {
                if epfd >= 0 {
                    let _ = epoll_ctl(epfd, EPOLL_CTL_ADD, r, EPOLLIN | EPOLLWAKEUP, 2);
                }
                (r, w)
            }
            Err(_) => (-1, -1),
        };

        let (bpf_gate, bpf_err) = match BpfGate::try_init() {
            Ok(g) => (Some(g), None),
            Err(e) => (None, Some(e)),
        };

        Self {
            mode: DozeMode::Active,
            bpf_gate,
            bpf_err,
            epfd,
            alarm_tfd,
            wake_pipe_rd,
            wake_pipe_wr,
            wake_fd_armed: false,
            suspend_leases: BTreeSet::new(),
            suspend_attempts: 0,
            suspend_successes: 0,
            suspend_aborts: 0,
            push_wakeups: 0,
            maint_windows: 0,
            last_push_app: None,
            last_push_latency_ms: 0,
        }
    }

    fn ensure_bpf(&mut self) -> Result<(), String> {
        if self.bpf_gate.is_none() {
            match BpfGate::try_init() {
                Ok(g) => {
                    self.bpf_gate = Some(g);
                    self.bpf_err = None;
                }
                Err(e) => {
                    self.bpf_err = Some(e.clone());
                    return Err(e);
                }
            }
        }
        Ok(())
    }

    fn set_net_blocked(&mut self, blocked: bool) -> Result<(), String> {
        self.ensure_bpf()?;
        if let Some(ref g) = self.bpf_gate {
            g.set_blocked(blocked)?;
        }
        Ok(())
    }

    fn set_tier3_timerslack(&self, slack_ns: u64) {
        if let Ok(rd) = fs::read_dir(TIER3_DIR) {
            for ent in rd.flatten() {
                if ent.path().is_dir() {
                    if let Ok(procs) = fs::read_to_string(ent.path().join("cgroup.procs")) {
                        for line in procs.lines() {
                            if let Ok(pid) = line.trim().parse::<i32>() {
                                write_proc_timerslack_ns(pid, slack_ns);
                            }
                        }
                    }
                }
            }
        }
    }

    fn enter_light_doze(&mut self) -> Result<(), String> {
        self.mode = DozeMode::LightDoze;
        self.set_net_blocked(true)?;
        self.set_tier3_timerslack(200_000_000);
        let _ = unix_request(LIFECYCLED_SOCK, "set_doze_mode LIGHT_DOZE");
        let _ = unix_request(LIFECYCLED_SOCK, "freeze_tier3");
        Ok(())
    }

    fn enter_deep_doze(&mut self) -> Result<(), String> {
        self.mode = DozeMode::DeepDoze;
        self.set_net_blocked(true)?;
        self.set_tier3_timerslack(250_000_000);
        let _ = unix_request(LIFECYCLED_SOCK, "set_doze_mode DEEP_DOZE");
        let _ = unix_request(LIFECYCLED_SOCK, "freeze_tier3");
        Ok(())
    }

    fn exit_doze(&mut self) -> Result<(), String> {
        self.mode = DozeMode::Active;
        let _ = self.set_net_blocked(false);
        self.set_tier3_timerslack(50_000);
        let _ = unix_request(LIFECYCLED_SOCK, "set_doze_mode ACTIVE");
        let _ = unix_request(LIFECYCLED_SOCK, "thaw_tier3");
        Ok(())
    }

    fn trigger_wake_event(&mut self) {
        if self.wake_pipe_wr >= 0 {
            let b = [1u8; 1];
            unsafe {
                libc_write(self.wake_pipe_wr, b.as_ptr(), 1);
            }
            self.wake_fd_armed = true;
            // Poll epoll once to consume EPOLLET/EPOLLWAKEUP state change into wakeup source tracking
            if self.epfd >= 0 {
                let mut evs = [EpollEvent::default(); 4];
                let _ = epoll_wait(self.epfd, &mut evs, 0);
            }
        }
    }

    fn clear_wake_event(&mut self) {
        if self.wake_pipe_rd >= 0 {
            let mut buf = [0u8; 64];
            loop {
                let n = unsafe { avos_daemons::read(self.wake_pipe_rd, buf.as_mut_ptr() as *mut std::ffi::c_void, buf.len()) };
                if n <= 0 {
                    break;
                }
            }
            if self.epfd >= 0 {
                let mut evs = [EpollEvent::default(); 4];
                let _ = epoll_wait(self.epfd, &mut evs, 0);
            }
            self.wake_fd_armed = false;
        }
    }

    /// Runs Android SystemSuspend protocol:
    /// 1) verify 0 suspend leases & no unread `EPOLLWAKEUP` source
    /// 2) read `/sys/power/wakeup_count`
    /// 3) arm `CLOCK_BOOTTIME_ALARM` timerfd + PL031 `/sys/class/rtc/rtc0/wakealarm`
    /// 4) write `/sys/power/wakeup_count`
    /// 5) write `freeze` (`s2idle`) to `/sys/power/state`
    fn suspend_once(&mut self, alarm_ms: u64, state_name: &str) -> Result<String, String> {
        self.suspend_attempts += 1;
        if !self.suspend_leases.is_empty() || self.wake_fd_armed {
            self.suspend_aborts += 1;
            return Err(format!(
                "suspend blocked by active wakeup source (leases={}, epoll_wake={})",
                self.suspend_leases.len(),
                self.wake_fd_armed
            ));
        }

        let wc_before = read_trimmed("/sys/power/wakeup_count")
            .map_err(|e| format!("read wakeup_count: {e}"))?;

        if alarm_ms > 0 {
            let secs = (alarm_ms + 999) / 1000;
            // Disarm any <2s kernel alarmtimer timerfd collision before entering s2idle
            // when waking via hardware PL031 /sys/class/rtc/rtc0/wakealarm (or re-arm >= 3s).
            if self.alarm_tfd >= 0 {
                let _ = timerfd_settime_rel(self.alarm_tfd, 0, 0);
                let _ = drain_u64_fd(self.alarm_tfd);
            }
            let _ = write_str("/sys/class/rtc/rtc0/device/power/wakeup", "enabled\n");
            let _ = write_str("/sys/class/rtc/rtc0/wakealarm", "0\n");
            let _ = write_str("/sys/class/rtc/rtc0/wakealarm", &format!("+{secs}\n"));
        }

        write_str("/sys/power/wakeup_count", &format!("{wc_before}\n"))
            .map_err(|e| {
                self.suspend_aborts += 1;
                format!("write wakeup_count: {e}")
            })?;

        let t0 = Instant::now();
        if let Err(e) = write_str("/sys/power/state", &format!("{state_name}\n")) {
            self.suspend_aborts += 1;
            return Err(format!("write /sys/power/state ({state_name}): {e}"));
        }
        let elapsed_ms = t0.elapsed().as_millis() as u64;
        if self.alarm_tfd >= 0 {
            let _ = drain_u64_fd(self.alarm_tfd);
        }
        let wc_after = read_trimmed("/sys/power/wakeup_count").unwrap_or_default();
        self.suspend_successes += 1;
        Ok(format!(
            r#"{{"ok":true,"state":"{}","elapsed_ms":{},"wc_before":"{}","wc_after":"{}"}}"#,
            json_escape(state_name),
            elapsed_ms,
            json_escape(&wc_before),
            json_escape(&wc_after)
        ))
    }
}

extern "C" {
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
    fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
}

unsafe fn libc_write(fd: i32, buf: *const u8, count: usize) -> isize {
    write(fd, buf as *const std::ffi::c_void, count)
}

fn make_pipe() -> std::io::Result<(RawFd, RawFd)> {
    let mut fds = [0i32; 2];
    let rc = unsafe { pipe2(fds.as_mut_ptr(), 0o4000 | 0o2000000) };
    if rc < 0 {
        Err(std::io::Error::last_os_error())
    } else {
        Ok((fds[0], fds[1]))
    }
}

fn deliver_push(state: &Arc<Mutex<DozeState>>, app: &str, payload: &str) -> String {
    let t0 = Instant::now();
    // Unblock app by moving it to Tier 2 and thawing it cleanly via lifecycled
    let lc_resp = unix_request(LIFECYCLED_SOCK, &format!("acquire_lease {app} push"))
        .unwrap_or_else(|e| format!("{e}"));
    let elapsed = t0.elapsed().as_millis() as u64;
    let mut st = state.lock().unwrap();
    st.push_wakeups += 1;
    st.last_push_app = Some(app.to_string());
    st.last_push_latency_ms = elapsed;
    format!(
        r#"{{"ok":true,"app":"{}","payload_len":{},"latency_ms":{},"lifecycled":"{}"}}"#,
        json_escape(app),
        payload.len(),
        elapsed,
        json_escape(&lc_resp)
    )
}

fn run_push_listener(state: Arc<Mutex<DozeState>>) {
    let listener = match bind_unix_socket(PUSH_SOCK_PATH) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("[avos-dozed] push listener failed: {e}");
            return;
        }
    };
    for conn in listener.incoming().flatten() {
        let st = Arc::clone(&state);
        thread::spawn(move || {
            let mut stream = conn;
            if verify_peer_root(&stream).is_err() {
                let _ = stream.write_all(b"{\"ok\":false,\"err\":\"permission denied\"}\n");
                let _ = stream.flush();
                return;
            }
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            if reader.read_line(&mut line).is_ok() {
                let mut parts = line.trim().splitn(2, ' ');
                let app = parts.next().unwrap_or("").trim();
                let payload = parts.next().unwrap_or("");
                let resp = if app.is_empty() {
                    r#"{"ok":false,"err":"missing app"}"#.to_string()
                } else {
                    deliver_push(&st, app, payload)
                };
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.write_all(b"\n");
            }
        });
    }
}

fn handle_cmd(state: &Arc<Mutex<DozeState>>, line: &str) -> String {
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.is_empty() {
        return r#"{"ok":false,"err":"empty command"}"#.to_string();
    }
    match parts[0] {
        "ping" => r#"{"ok":true,"pong":"dozed"}"#.to_string(),
        "status" => {
            let st = state.lock().unwrap();
            let net_blocked = st.bpf_gate.as_ref().map(|g| g.is_blocked()).unwrap_or(false);
            let attached = st.bpf_gate.as_ref().map(|g| g.attached_cgroups.join(",")).unwrap_or_default();
            format!(
                r#"{{"ok":true,"mode":"{}","bpf_attached":{},"bpf_cgroups":"{}","bpf_err":"{}","net_blocked":{},"alarm_tfd_ok":{},"wake_fd_armed":{},"suspend_leases":{},"suspend_attempts":{},"suspend_successes":{},"suspend_aborts":{},"push_wakeups":{},"maint_windows":{},"last_push_app":"{}","last_push_latency_ms":{}}}"#,
                st.mode.as_str(),
                st.bpf_gate.is_some(),
                json_escape(&attached),
                json_escape(st.bpf_err.as_deref().unwrap_or("")),
                net_blocked,
                st.alarm_tfd >= 0,
                st.wake_fd_armed,
                st.suspend_leases.len(),
                st.suspend_attempts,
                st.suspend_successes,
                st.suspend_aborts,
                st.push_wakeups,
                st.maint_windows,
                json_escape(st.last_push_app.as_deref().unwrap_or("")),
                st.last_push_latency_ms
            )
        }
        "enter_light" => {
            let mut st = state.lock().unwrap();
            match st.enter_light_doze() {
                Ok(()) => r#"{"ok":true,"mode":"LIGHT_DOZE","net_blocked":true}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "enter_deep" => {
            let mut st = state.lock().unwrap();
            match st.enter_deep_doze() {
                Ok(()) => r#"{"ok":true,"mode":"DEEP_DOZE","net_blocked":true}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "exit_doze" => {
            let mut st = state.lock().unwrap();
            match st.exit_doze() {
                Ok(()) => r#"{"ok":true,"mode":"ACTIVE","net_blocked":false}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "maint_window" => {
            let dur_ms: u64 = parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(500);
            let prev_mode = {
                let mut st = state.lock().unwrap();
                let prev = st.mode;
                st.mode = if prev == DozeMode::DeepDoze {
                    DozeMode::DeepMaint
                } else {
                    DozeMode::LightMaint
                };
                if let Err(e) = st.set_net_blocked(false) {
                    return format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e));
                }
                let _ = unix_request(LIFECYCLED_SOCK, "thaw_tier3");
                st.maint_windows += 1;
                prev
            };
            thread::sleep(Duration::from_millis(dur_ms));
            let mut st = state.lock().unwrap();
            let _ = st.set_net_blocked(true);
            let _ = unix_request(LIFECYCLED_SOCK, "freeze_tier3");
            st.mode = prev_mode;
            format!(r#"{{"ok":true,"maint_ms":{dur_ms},"restored_mode":"{}"}}"#, prev_mode.as_str())
        }
        "net_gate" if parts.len() >= 2 => {
            let blk = matches!(parts[1], "on" | "1" | "block" | "true");
            let mut st = state.lock().unwrap();
            match st.set_net_blocked(blk) {
                Ok(()) => format!(r#"{{"ok":true,"net_blocked":{blk}}}"#),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "reattach_bpf" => {
            let mut st = state.lock().unwrap();
            st.bpf_gate = None;
            match st.ensure_bpf() {
                Ok(()) => r#"{"ok":true,"bpf_attached":true}"#.to_string(),
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "push" if parts.len() >= 2 => {
            let app = parts[1];
            let payload = parts.get(2).copied().unwrap_or("ping");
            deliver_push(state, app, payload)
        }
        "acquire_suspend_lease" if parts.len() >= 2 => {
            let mut st = state.lock().unwrap();
            st.suspend_leases.insert(parts[1].to_string());
            format!(r#"{{"ok":true,"suspend_leases":{}}}"#, st.suspend_leases.len())
        }
        "release_suspend_lease" if parts.len() >= 2 => {
            let mut st = state.lock().unwrap();
            st.suspend_leases.remove(parts[1]);
            format!(r#"{{"ok":true,"suspend_leases":{}}}"#, st.suspend_leases.len())
        }
        "trigger_wake_event" => {
            let mut st = state.lock().unwrap();
            st.trigger_wake_event();
            format!(r#"{{"ok":true,"wake_fd_armed":{}}}"#, st.wake_fd_armed)
        }
        "clear_wake_event" => {
            let mut st = state.lock().unwrap();
            st.clear_wake_event();
            format!(r#"{{"ok":true,"wake_fd_armed":{}}}"#, st.wake_fd_armed)
        }
        "suspend_once" => {
            let alarm_ms: u64 = parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(2000);
            let sname = parts.get(2).copied().unwrap_or("freeze");
            let mut st = state.lock().unwrap();
            match st.suspend_once(alarm_ms, sname) {
                Ok(json) => json,
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "arm_boottime_alarm" => {
            let delay_ms: u64 = parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(200);
            let st = state.lock().unwrap();
            if st.alarm_tfd < 0 {
                return r#"{"ok":false,"err":"alarm_tfd unavailable"}"#.to_string();
            }
            let _ = drain_u64_fd(st.alarm_tfd);
            match timerfd_settime_rel(st.alarm_tfd, delay_ms, 0) {
                Ok(()) => {
                    if st.epfd >= 0 {
                        let mut evs = [EpollEvent::default(); 4];
                        let t0 = Instant::now();
                        let n = epoll_wait(st.epfd, &mut evs, (delay_ms as i32) + 1000).unwrap_or(0);
                        let fired = drain_u64_fd(st.alarm_tfd);
                        let _ = close;
                        let _ = now_unix_ms();
                        format!(
                            r#"{{"ok":true,"epoll_n":{n},"fired":{fired},"elapsed_ms":{}}}"#,
                            t0.elapsed().as_millis()
                        )
                    } else {
                        r#"{"ok":true,"armed":true}"#.to_string()
                    }
                }
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
            }
        }
        _ => format!(r#"{{"ok":false,"err":"unknown command {}"}}"#, json_escape(parts[0])),
    }
}

fn handle_client(state: Arc<Mutex<DozeState>>, mut stream: UnixStream) {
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
                eprintln!("avos-dozed ipc error: {e}");
                std::process::exit(1);
            }
        }
    }

    let _ = fs::create_dir_all(TIER0_DIR);
    let _ = add_pid_to_cgroup(TIER0_DIR, std::process::id() as i32);

    let state = Arc::new(Mutex::new(DozeState::new()));
    let push_st = Arc::clone(&state);
    thread::spawn(move || run_push_listener(push_st));

    let listener = bind_unix_socket(SOCK_PATH).expect("bind /run/avos/dozed.sock");
    eprintln!("[avos-dozed] listening on {SOCK_PATH}");
    for conn in listener.incoming().flatten() {
        let st = Arc::clone(&state);
        thread::spawn(move || handle_client(st, conn));
    }
}
