// SPDX-License-Identifier: Apache-2.0
//! Kernel tracing subsystem: unified tracefs & debugfs/tracing, /proc/kallsyms,
//! ftrace (function & function_graph with depth/us), per-CPU ring buffers,
//! dynamic instances, syscall/sched/signal/fault/net tracepoints with filters &
//! triggers, validated kprobes/uprobes, and stack tracer.
extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{
    bytes_eq, bytes_slice_to_utf8_string, bytes_starts_with, bytes_trim, parse_i64_dec,
    parse_u64_dec, parse_u64_hex, push_dec_i64, push_dec_u64, push_dec_u64_padded, push_hex_u64,
    push_hex_u64_padded, slice_copy, str_eq, str_trim, u64_to_le, vec_from_slice,
};
use vfs::{Attr, DirEntry, FileSystem, Ino, SetAttr, StatFs, S_IFDIR, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;


pub use image_io::trace::*;

verus! {

pub const TRACEFS_MAGIC: u64 = 0x7472_6163;
pub const DEBUGFS_MAGIC: u64 = 0x6462_6720;

#[repr(C, align(128))]
pub struct TraceHotFlags {
    pub stack_tracer: AtomicU32Cell,
    pub mask: AtomicU32Cell,
}

/// Read-mostly trace enable flags isolated on their own 128-byte cache line.
pub exec static TRACE_HOT: TraceHotFlags = TraceHotFlags {
    stack_tracer: AtomicU32Cell::new(0),
    mask: AtomicU32Cell::new(0),
};
/// Controlled via `/proc/sys/kernel/ftrace_enabled`.
pub exec static FTRACE_ENABLED: AtomicU32Cell = AtomicU32Cell::new(1);
/// Controlled via `/proc/sys/kernel/kptr_restrict` (0=visible, 1=CAP_SYSLOG, 2=masked).
pub exec static KPTR_RESTRICT: AtomicU32Cell = AtomicU32Cell::new(0);


exec static FILTER_BITS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static NOTRACE_BITS: AtomicU64Cell = AtomicU64Cell::new(0);


exec static TRACER_MODE: AtomicU32Cell = AtomicU32Cell::new(TRACER_NOP);
exec static TRACING_ON: AtomicU32Cell = AtomicU32Cell::new(1);
exec static BUFFER_SIZE_KB: AtomicU32Cell = AtomicU32Cell::new(1408);

exec static TRACEABLE_FUNCS: [&str; 20] = [
    "do_syscall",
    "do_sys_openat2",
    "vfs_open",
    "vfs_read",
    "vfs_write",
    "vfs_getattr",
    "vfs_statx",
    "vfs_readdir",
    "schedule",
    "scheduler_tick",
    "do_signal",
    "send_process_info",
    "timer_interrupt",
    "sleep_ns",
    "sys_bpf",
    "run_prog",
    "sys_perf_event_open",
    "sys_epoll_pwait",
    "trace_emit_event",
    "kprobe_handler",
];



const MAX_CPUS: usize = crate::percpu::MAX_CPUS;
const NUM_TRACEABLE: usize = 20;
const NUM_EVENTS: usize = 54;

exec static ROOT_CPU_CLASSES: [LockClass; MAX_CPUS] = [
    LockClass::new("trace_ring_0"),
    LockClass::new("trace_ring_1"),
    LockClass::new("trace_ring_2"),
    LockClass::new("trace_ring_3"),
    LockClass::new("trace_ring_4"),
    LockClass::new("trace_ring_5"),
    LockClass::new("trace_ring_6"),
    LockClass::new("trace_ring_7"),
];
exec static ROOT_CPU_RINGS: [SpinLock<TraceRing>; MAX_CPUS] = [
    SpinLock::new(&ROOT_CPU_CLASSES[0], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[1], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[2], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[3], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[4], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[5], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[6], trace_ring_init()),
    SpinLock::new(&ROOT_CPU_CLASSES[7], trace_ring_init()),
];

exec static TRACE_SEQ: AtomicU64Cell = AtomicU64Cell::new(0);

pub trait TraceBpfHook: Send + Sync {
    fn run(&self, attach_kind: u32, target_id: u64, ctx: &mut [u8]);
}

exec static TRACE_BPF_CLASS: LockClass = LockClass::new("trace_bpf_hook");
exec static TRACE_BPF_HOOK: SpinLock<Option<&'static dyn TraceBpfHook>> =
    SpinLock::new(&TRACE_BPF_CLASS, None);

pub fn set_trace_bpf_hook(h: &'static dyn TraceBpfHook) {
    *TRACE_BPF_HOOK.lock_irqsave() = Some(h);
}

pub fn dispatch_trace_bpf_hooks(attach_kind: u32, target_id: u64, ctx: &mut [u8]) {
    if !crate::bpf::has_trace_bpf_hooks() {
        return;
    }
    let h = *TRACE_BPF_HOOK.lock_irqsave();
    if let Some(f) = h {
        f.run(attach_kind, target_id, ctx);
    }
}
exec static PIPE_WAIT_CLASS: LockClass = LockClass::new("trace_pipe_wq");
exec static PIPE_WQ: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&PIPE_WAIT_CLASS);
exec static PIPE_WAKE_PENDING: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);
exec static HAS_INSTANCES: AtomicU32Cell = AtomicU32Cell::new(0);
exec static TRACE_CLOCK_MODE: AtomicU32Cell = AtomicU32Cell::new(0);
exec static MAX_GRAPH_DEPTH: AtomicU32Cell = AtomicU32Cell::new(0);
exec static TRACING_MAX_LATENCY: AtomicU64Cell = AtomicU64Cell::new(0);
exec static TRACE_CPUMASK: AtomicU64Cell = AtomicU64Cell::new(0xff);
exec static FUNC_PROFILE_EN: AtomicU32Cell = AtomicU32Cell::new(0);
exec static TRACE_OPTIONS_BITS: AtomicU32Cell = AtomicU32Cell::new(0x00da_a301);

exec static CLOCK_NAMES: [&str; 6] = ["local", "global", "counter", "uptime", "mono", "mono_raw"];
exec static TRACE_OPT_NAMES: [&str; 24] = [
    "print-parent", "sym-offset", "sym-addr", "verbose", "raw", "hex", "bin", "block",
    "trace_printk", "annotate", "userstacktrace", "sym-userobj", "printk-msg-only",
    "context-info", "latency-format", "record-cmd", "record-tgid", "overwrite",
    "disable_on_free", "irq-info", "markers", "event-fork", "display-graph", "graph-time",
];

struct EvField { ty: &'static str, name: &'static str, off: u16, size: u16, signed: u8 }
struct EventDef { id: u64, cat: &'static str, name: &'static str, fields: &'static [EvField], fmt_str: &'static str }

exec static EV_CATS: [&str; 22] = [
    "syscalls", "sched", "signal", "exceptions", "kmem", "net", "skb",
    "tcp", "udp", "sock", "fib", "fib6", "icmp", "neigh", "bpf",
    "irq", "timer", "power", "vmscan", "lock", "ipc", "binder",
];

exec static STATIC_EVENTS: [EventDef; NUM_EVENTS] = [
    EventDef {
        id: 100, cat: "syscalls", name: "sys_enter_openat",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "int", name: "dfd", off: 16, size: 8, signed: 0 },
            EvField { ty: "const char *", name: "filename", off: 24, size: 8, signed: 0 },
            EvField { ty: "int", name: "flags", off: 32, size: 8, signed: 0 },
            EvField { ty: "umode_t", name: "mode", off: 40, size: 8, signed: 0 },
        ],
        fmt_str: "\"dfd: 0x%08lx, filename: %s, flags: 0x%08lx, mode: 0x%08lx\", ((unsigned long)(REC->dfd)), REC->filename, ((unsigned long)(REC->flags)), ((unsigned long)(REC->mode))",
    },
    EventDef {
        id: 101, cat: "syscalls", name: "sys_exit_openat",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "long", name: "ret", off: 16, size: 8, signed: 1 },
        ],
        fmt_str: "\"0x%lx\", REC->ret",
    },
    EventDef {
        id: 102, cat: "syscalls", name: "sys_enter_read",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "unsigned int", name: "fd", off: 16, size: 8, signed: 0 },
            EvField { ty: "char *", name: "buf", off: 24, size: 8, signed: 0 },
            EvField { ty: "size_t", name: "count", off: 32, size: 8, signed: 0 },
        ],
        fmt_str: "\"fd: 0x%08lx, buf: 0x%08lx, count: 0x%08lx\", REC->fd, REC->buf, REC->count",
    },
    EventDef {
        id: 103, cat: "syscalls", name: "sys_exit_read",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "long", name: "ret", off: 16, size: 8, signed: 1 },
        ],
        fmt_str: "\"0x%lx\", REC->ret",
    },
    EventDef {
        id: 104, cat: "syscalls", name: "sys_enter_write",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "unsigned int", name: "fd", off: 16, size: 8, signed: 0 },
            EvField { ty: "const char *", name: "buf", off: 24, size: 8, signed: 0 },
            EvField { ty: "size_t", name: "count", off: 32, size: 8, signed: 0 },
        ],
        fmt_str: "\"fd: 0x%08lx, buf: 0x%08lx, count: 0x%08lx\", REC->fd, REC->buf, REC->count",
    },
    EventDef {
        id: 105, cat: "syscalls", name: "sys_exit_write",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "long", name: "ret", off: 16, size: 8, signed: 1 },
        ],
        fmt_str: "\"0x%lx\", REC->ret",
    },
    EventDef {
        id: 106, cat: "syscalls", name: "sys_enter_bpf",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "int", name: "cmd", off: 16, size: 8, signed: 0 },
            EvField { ty: "union bpf_attr *", name: "uattr", off: 24, size: 8, signed: 0 },
            EvField { ty: "unsigned int", name: "size", off: 32, size: 8, signed: 0 },
        ],
        fmt_str: "\"cmd: 0x%08lx, uattr: 0x%08lx, size: 0x%08lx\", REC->cmd, REC->uattr, REC->size",
    },
    EventDef {
        id: 107, cat: "syscalls", name: "sys_exit_bpf",
        fields: &[
            EvField { ty: "int", name: "__syscall_nr", off: 8, size: 4, signed: 1 },
            EvField { ty: "long", name: "ret", off: 16, size: 8, signed: 1 },
        ],
        fmt_str: "\"0x%lx\", REC->ret",
    },
    EventDef {
        id: 200, cat: "sched", name: "sched_switch",
        fields: &[
            EvField { ty: "char", name: "prev_comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "prev_pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "int", name: "prev_prio", off: 28, size: 4, signed: 1 },
            EvField { ty: "long", name: "prev_state", off: 32, size: 8, signed: 1 },
            EvField { ty: "char", name: "next_comm[16]", off: 40, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "next_pid", off: 56, size: 4, signed: 1 },
            EvField { ty: "int", name: "next_prio", off: 60, size: 4, signed: 1 },
        ],
        fmt_str: "\"prev_comm=%s prev_pid=%d prev_prio=%d prev_state=%ld ==> next_comm=%s next_pid=%d next_prio=%d\", REC->prev_comm, REC->prev_pid, REC->prev_prio, REC->prev_state, REC->next_comm, REC->next_pid, REC->next_prio",
    },
    EventDef {
        id: 201, cat: "sched", name: "sched_wakeup",
        fields: &[
            EvField { ty: "char", name: "comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "int", name: "prio", off: 28, size: 4, signed: 1 },
            EvField { ty: "int", name: "target_cpu", off: 32, size: 4, signed: 1 },
        ],
        fmt_str: "\"comm=%s pid=%d prio=%d target_cpu=%03d\", REC->comm, REC->pid, REC->prio, REC->target_cpu",
    },
    EventDef {
        id: 202, cat: "sched", name: "sched_process_fork",
        fields: &[
            EvField { ty: "char", name: "parent_comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "parent_pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "char", name: "child_comm[16]", off: 28, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "child_pid", off: 44, size: 4, signed: 1 },
        ],
        fmt_str: "\"comm=%s pid=%d child_comm=%s child_pid=%d\", REC->parent_comm, REC->parent_pid, REC->child_comm, REC->child_pid",
    },
    EventDef {
        id: 203, cat: "sched", name: "sched_process_exit",
        fields: &[
            EvField { ty: "char", name: "comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "int", name: "prio", off: 28, size: 4, signed: 1 },
        ],
        fmt_str: "\"comm=%s pid=%d prio=%d\", REC->comm, REC->pid, REC->prio",
    },
    EventDef {
        id: 300, cat: "signal", name: "signal_generate",
        fields: &[
            EvField { ty: "int", name: "sig", off: 8, size: 4, signed: 1 },
            EvField { ty: "int", name: "errno", off: 12, size: 4, signed: 1 },
            EvField { ty: "int", name: "code", off: 16, size: 4, signed: 1 },
            EvField { ty: "char", name: "comm[16]", off: 20, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "pid", off: 36, size: 4, signed: 1 },
            EvField { ty: "int", name: "grp", off: 40, size: 4, signed: 1 },
            EvField { ty: "int", name: "res", off: 44, size: 4, signed: 1 },
        ],
        fmt_str: "\"sig=%d errno=%d code=%d comm=%s pid=%d grp=%d res=%d\", REC->sig, REC->errno, REC->code, REC->comm, REC->pid, REC->grp, REC->res",
    },
    EventDef {
        id: 301, cat: "signal", name: "signal_deliver",
        fields: &[
            EvField { ty: "int", name: "sig", off: 8, size: 4, signed: 1 },
            EvField { ty: "int", name: "errno", off: 12, size: 4, signed: 1 },
            EvField { ty: "int", name: "code", off: 16, size: 4, signed: 1 },
            EvField { ty: "unsigned long", name: "sa_handler", off: 24, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "sa_flags", off: 32, size: 8, signed: 0 },
        ],
        fmt_str: "\"sig=%d errno=%d code=%d sa_handler=%lx sa_flags=%lx\", REC->sig, REC->errno, REC->code, REC->sa_handler, REC->sa_flags",
    },
    EventDef {
        id: 400, cat: "exceptions", name: "page_fault_user",
        fields: &[
            EvField { ty: "unsigned long", name: "address", off: 8, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "ip", off: 16, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "error_code", off: 24, size: 8, signed: 0 },
        ],
        fmt_str: "\"address=%p ip=%p error_code=0x%lx\", (void *)REC->address, (void *)REC->ip, REC->error_code",
    },
    EventDef {
        id: 401, cat: "exceptions", name: "page_fault_kernel",
        fields: &[
            EvField { ty: "unsigned long", name: "address", off: 8, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "ip", off: 16, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "error_code", off: 24, size: 8, signed: 0 },
        ],
        fmt_str: "\"address=%p ip=%p error_code=0x%lx\", (void *)REC->address, (void *)REC->ip, REC->error_code",
    },
    EventDef {
        id: 402, cat: "kmem", name: "mm_kernel_pagefault",
        fields: &[
            EvField { ty: "unsigned long", name: "address", off: 8, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "ip", off: 16, size: 8, signed: 0 },
            EvField { ty: "unsigned long", name: "error_code", off: 24, size: 8, signed: 0 },
        ],
        fmt_str: "\"address=%p ip=%p error_code=0x%lx\", (void *)REC->address, (void *)REC->ip, REC->error_code",
    },
    EventDef {
        id: 403, cat: "kmem", name: "kmalloc",
        fields: &[
            EvField { ty: "unsigned long", name: "call_site", off: 8, size: 8, signed: 0 },
            EvField { ty: "const void *", name: "ptr", off: 16, size: 8, signed: 0 },
            EvField { ty: "size_t", name: "bytes_req", off: 24, size: 8, signed: 0 },
            EvField { ty: "size_t", name: "bytes_alloc", off: 32, size: 8, signed: 0 },
            EvField { ty: "gfp_t", name: "gfp_flags", off: 40, size: 4, signed: 0 },
        ],
        fmt_str: "\"call_site=%lx ptr=%p bytes_req=%zu bytes_alloc=%zu gfp_flags=0x%x\", REC->call_site, REC->ptr, REC->bytes_req, REC->bytes_alloc, REC->gfp_flags",
    },
    EventDef {
        id: 404, cat: "kmem", name: "kfree",
        fields: &[
            EvField { ty: "unsigned long", name: "call_site", off: 8, size: 8, signed: 0 },
            EvField { ty: "const void *", name: "ptr", off: 16, size: 8, signed: 0 },
        ],
        fmt_str: "\"call_site=%lx ptr=%p\", REC->call_site, REC->ptr",
    },
    EventDef {
        id: 500, cat: "net", name: "netif_receive_skb",
        fields: &[
            EvField { ty: "void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "unsigned int", name: "len", off: 16, size: 4, signed: 0 },
            EvField { ty: "__data_loc char[]", name: "name", off: 20, size: 4, signed: 0 },
        ],
        fmt_str: "\"dev=%s skbaddr=%p len=%u\", REC->name, REC->skbaddr, REC->len",
    },
    EventDef {
        id: 501, cat: "net", name: "net_dev_xmit",
        fields: &[
            EvField { ty: "void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "unsigned int", name: "len", off: 16, size: 4, signed: 0 },
            EvField { ty: "int", name: "rc", off: 20, size: 4, signed: 1 },
            EvField { ty: "__data_loc char[]", name: "name", off: 24, size: 4, signed: 0 },
        ],
        fmt_str: "\"dev=%s skbaddr=%p len=%u rc=%d\", REC->name, REC->skbaddr, REC->len, REC->rc",
    },
    EventDef {
        id: 502, cat: "net", name: "net_dev_queue",
        fields: &[
            EvField { ty: "void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "unsigned int", name: "len", off: 16, size: 4, signed: 0 },
            EvField { ty: "__data_loc char[]", name: "name", off: 20, size: 4, signed: 0 },
        ],
        fmt_str: "\"dev=%s skbaddr=%p len=%u\", REC->name, REC->skbaddr, REC->len",
    },
    EventDef {
        id: 510, cat: "skb", name: "kfree_skb",
        fields: &[
            EvField { ty: "void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "void *", name: "location", off: 16, size: 8, signed: 0 },
            EvField { ty: "unsigned short", name: "protocol", off: 24, size: 2, signed: 0 },
            EvField { ty: "int", name: "reason", off: 28, size: 4, signed: 1 },
        ],
        fmt_str: "\"skbaddr=%p protocol=0x%04x location=%p reason=%d\", REC->skbaddr, REC->protocol, REC->location, REC->reason",
    },
    EventDef {
        id: 511, cat: "skb", name: "consume_skb",
        fields: &[
            EvField { ty: "void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
        ],
        fmt_str: "\"skbaddr=%p\", REC->skbaddr",
    },
    EventDef {
        id: 520, cat: "tcp", name: "tcp_probe",
        fields: &[
            EvField { ty: "__u16", name: "sport", off: 8, size: 2, signed: 0 },
            EvField { ty: "__u16", name: "dport", off: 10, size: 2, signed: 0 },
            EvField { ty: "__u32", name: "mark", off: 12, size: 4, signed: 0 },
            EvField { ty: "__u16", name: "data_len", off: 16, size: 2, signed: 0 },
            EvField { ty: "__u32", name: "snd_nxt", off: 20, size: 4, signed: 0 },
            EvField { ty: "__u32", name: "snd_una", off: 24, size: 4, signed: 0 },
            EvField { ty: "__u32", name: "snd_cwnd", off: 28, size: 4, signed: 0 },
            EvField { ty: "__u32", name: "ssthresh", off: 32, size: 4, signed: 0 },
            EvField { ty: "__u32", name: "snd_wnd", off: 36, size: 4, signed: 0 },
            EvField { ty: "__u32", name: "srtt", off: 40, size: 4, signed: 0 },
            EvField { ty: "__u32", name: "rcv_wnd", off: 44, size: 4, signed: 0 },
        ],
        fmt_str: "\"sport=%u dport=%u length=%u snd_nxt=0x%x snd_una=0x%x snd_cwnd=%u ssthresh=%u snd_wnd=%u srtt=%u rcv_wnd=%u\", REC->sport, REC->dport, REC->data_len, REC->snd_nxt, REC->snd_una, REC->snd_cwnd, REC->ssthresh, REC->snd_wnd, REC->srtt, REC->rcv_wnd",
    },
    EventDef {
        id: 521, cat: "tcp", name: "tcp_retransmit_skb",
        fields: &[
            EvField { ty: "const void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "const void *", name: "skaddr", off: 16, size: 8, signed: 0 },
            EvField { ty: "__u16", name: "sport", off: 24, size: 2, signed: 0 },
            EvField { ty: "__u16", name: "dport", off: 26, size: 2, signed: 0 },
            EvField { ty: "int", name: "state", off: 28, size: 4, signed: 1 },
        ],
        fmt_str: "\"skbaddr=%p skaddr=%p sport=%u dport=%u state=%d\", REC->skbaddr, REC->skaddr, REC->sport, REC->dport, REC->state",
    },
    EventDef {
        id: 530, cat: "udp", name: "udp_fail_queue_rcv_skb",
        fields: &[
            EvField { ty: "int", name: "rc", off: 8, size: 4, signed: 1 },
            EvField { ty: "__u16", name: "lport", off: 12, size: 2, signed: 0 },
        ],
        fmt_str: "\"rc=%d port=%u\", REC->rc, REC->lport",
    },
    EventDef {
        id: 540, cat: "sock", name: "inet_sock_set_state",
        fields: &[
            EvField { ty: "const void *", name: "skaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "int", name: "oldstate", off: 16, size: 4, signed: 1 },
            EvField { ty: "int", name: "newstate", off: 20, size: 4, signed: 1 },
            EvField { ty: "__u16", name: "sport", off: 24, size: 2, signed: 0 },
            EvField { ty: "__u16", name: "dport", off: 26, size: 2, signed: 0 },
            EvField { ty: "__u16", name: "family", off: 28, size: 2, signed: 0 },
            EvField { ty: "__u16", name: "protocol", off: 30, size: 2, signed: 0 },
        ],
        fmt_str: "\"family=%d protocol=%d sport=%u dport=%u oldstate=%d newstate=%d\", REC->family, REC->protocol, REC->sport, REC->dport, REC->oldstate, REC->newstate",
    },
    EventDef {
        id: 550, cat: "fib", name: "fib_table_lookup",
        fields: &[
            EvField { ty: "u32", name: "tb_id", off: 8, size: 4, signed: 0 },
            EvField { ty: "int", name: "err", off: 12, size: 4, signed: 1 },
            EvField { ty: "int", name: "oif", off: 16, size: 4, signed: 1 },
            EvField { ty: "int", name: "iif", off: 20, size: 4, signed: 1 },
            EvField { ty: "u8", name: "proto", off: 24, size: 1, signed: 0 },
            EvField { ty: "u16", name: "sport", off: 26, size: 2, signed: 0 },
            EvField { ty: "u16", name: "dport", off: 28, size: 2, signed: 0 },
        ],
        fmt_str: "\"table %u oif %d iif %d proto %u %u/%u err %d\", REC->tb_id, REC->oif, REC->iif, REC->proto, REC->sport, REC->dport, REC->err",
    },
    EventDef {
        id: 560, cat: "fib6", name: "fib6_table_lookup",
        fields: &[
            EvField { ty: "u32", name: "tb_id", off: 8, size: 4, signed: 0 },
            EvField { ty: "int", name: "err", off: 12, size: 4, signed: 1 },
            EvField { ty: "int", name: "oif", off: 16, size: 4, signed: 1 },
            EvField { ty: "int", name: "iif", off: 20, size: 4, signed: 1 },
            EvField { ty: "u8", name: "proto", off: 24, size: 1, signed: 0 },
            EvField { ty: "u16", name: "sport", off: 26, size: 2, signed: 0 },
            EvField { ty: "u16", name: "dport", off: 28, size: 2, signed: 0 },
        ],
        fmt_str: "\"table %u oif %d iif %d proto %u %u/%u err %d\", REC->tb_id, REC->oif, REC->iif, REC->proto, REC->sport, REC->dport, REC->err",
    },
    EventDef {
        id: 570, cat: "icmp", name: "icmp_send",
        fields: &[
            EvField { ty: "const void *", name: "skbaddr", off: 8, size: 8, signed: 0 },
            EvField { ty: "int", name: "type", off: 16, size: 4, signed: 1 },
            EvField { ty: "int", name: "code", off: 20, size: 4, signed: 1 },
        ],
        fmt_str: "\"skbaddr=%p type=%d code=%d\", REC->skbaddr, REC->type, REC->code",
    },
    EventDef {
        id: 580, cat: "neigh", name: "neigh_update",
        fields: &[
            EvField { ty: "int", name: "family", off: 8, size: 4, signed: 1 },
            EvField { ty: "__data_loc char[]", name: "dev", off: 12, size: 4, signed: 0 },
            EvField { ty: "u8", name: "old", off: 16, size: 1, signed: 0 },
            EvField { ty: "u8", name: "new", off: 17, size: 1, signed: 0 },
        ],
        fmt_str: "\"family=%d dev=%s old=%u new=%u\", REC->family, REC->dev, REC->old, REC->new",
    },
    EventDef {
        id: 590, cat: "bpf", name: "bpf_trace_printk",
        fields: &[
            EvField { ty: "__data_loc char[]", name: "bpf_string", off: 8, size: 4, signed: 0 },
        ],
        fmt_str: "\"%s\", REC->bpf_string",
    },
    EventDef {
        id: 204, cat: "sched", name: "sched_waking",
        fields: &[
            EvField { ty: "char", name: "comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "int", name: "prio", off: 28, size: 4, signed: 1 },
            EvField { ty: "int", name: "target_cpu", off: 32, size: 4, signed: 1 },
        ],
        fmt_str: "\"comm=%s pid=%d prio=%d target_cpu=%03d\", REC->comm, REC->pid, REC->prio, REC->target_cpu",
    },
    EventDef {
        id: 205, cat: "sched", name: "sched_migrate_task",
        fields: &[
            EvField { ty: "char", name: "comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "int", name: "orig_cpu", off: 28, size: 4, signed: 1 },
            EvField { ty: "int", name: "dest_cpu", off: 32, size: 4, signed: 1 },
        ],
        fmt_str: "\"comm=%s pid=%d orig_cpu=%d dest_cpu=%d\", REC->comm, REC->pid, REC->orig_cpu, REC->dest_cpu",
    },
    EventDef {
        id: 206, cat: "sched", name: "sched_stat_runtime",
        fields: &[
            EvField { ty: "char", name: "comm[16]", off: 8, size: 16, signed: 0 },
            EvField { ty: "pid_t", name: "pid", off: 24, size: 4, signed: 1 },
            EvField { ty: "u64", name: "runtime", off: 32, size: 8, signed: 0 },
            EvField { ty: "u64", name: "vruntime", off: 40, size: 8, signed: 0 },
        ],
        fmt_str: "\"comm=%s pid=%d runtime=%llu vruntime=%llu\", REC->comm, REC->pid, REC->runtime, REC->vruntime",
    },
    EventDef {
        id: 207, cat: "sched", name: "sched_blocked_reason",
        fields: &[
            EvField { ty: "pid_t", name: "pid", off: 8, size: 4, signed: 1 },
            EvField { ty: "u64", name: "caller", off: 16, size: 8, signed: 0 },
            EvField { ty: "u8", name: "iowait", off: 24, size: 1, signed: 0 },
        ],
        fmt_str: "\"pid=%d iowait=%u caller=0x%llx\", REC->pid, REC->iowait, REC->caller",
    },
    EventDef {
        id: 208, cat: "sched", name: "sched_util_clamp",
        fields: &[
            EvField { ty: "pid_t", name: "pid", off: 8, size: 4, signed: 1 },
            EvField { ty: "u32", name: "util_min", off: 12, size: 4, signed: 0 },
            EvField { ty: "u32", name: "util_max", off: 16, size: 4, signed: 0 },
        ],
        fmt_str: "\"pid=%d util_min=%u util_max=%u\", REC->pid, REC->util_min, REC->util_max",
    },
    EventDef {
        id: 209, cat: "sched", name: "sched_pelt_se",
        fields: &[
            EvField { ty: "int", name: "cpu", off: 8, size: 4, signed: 1 },
            EvField { ty: "u64", name: "util_avg", off: 16, size: 8, signed: 0 },
        ],
        fmt_str: "\"cpu=%d util_avg=%llu\", REC->cpu, REC->util_avg",
    },
    EventDef {
        id: 600, cat: "irq", name: "irq_handler_entry",
        fields: &[
            EvField { ty: "int", name: "irq", off: 8, size: 4, signed: 1 },
        ],
        fmt_str: "\"irq=%d\", REC->irq",
    },
    EventDef {
        id: 601, cat: "irq", name: "irq_handler_exit",
        fields: &[
            EvField { ty: "int", name: "irq", off: 8, size: 4, signed: 1 },
            EvField { ty: "int", name: "ret", off: 12, size: 4, signed: 1 },
        ],
        fmt_str: "\"irq=%d ret=%d\", REC->irq, REC->ret",
    },
    EventDef {
        id: 610, cat: "timer", name: "hrtimer_expire_entry",
        fields: &[
            EvField { ty: "u64", name: "hrtimer", off: 8, size: 8, signed: 0 },
            EvField { ty: "u64", name: "now", off: 16, size: 8, signed: 0 },
        ],
        fmt_str: "\"hrtimer=%llu now=%llu\", REC->hrtimer, REC->now",
    },
    EventDef {
        id: 620, cat: "power", name: "cpu_idle",
        fields: &[
            EvField { ty: "u32", name: "state", off: 8, size: 4, signed: 0 },
            EvField { ty: "u32", name: "cpu_id", off: 12, size: 4, signed: 0 },
        ],
        fmt_str: "\"state=%u cpu_id=%u\", REC->state, REC->cpu_id",
    },
    EventDef {
        id: 621, cat: "power", name: "cpu_frequency",
        fields: &[
            EvField { ty: "u32", name: "state", off: 8, size: 4, signed: 0 },
            EvField { ty: "u32", name: "cpu_id", off: 12, size: 4, signed: 0 },
        ],
        fmt_str: "\"state=%u cpu_id=%u\", REC->state, REC->cpu_id",
    },
    EventDef {
        id: 622, cat: "power", name: "wakeup_source_activate",
        fields: &[
            EvField { ty: "__data_loc char[]", name: "name", off: 8, size: 4, signed: 0 },
        ],
        fmt_str: "\"%s\", REC->name",
    },
    EventDef {
        id: 623, cat: "power", name: "wakeup_source_deactivate",
        fields: &[
            EvField { ty: "__data_loc char[]", name: "name", off: 8, size: 4, signed: 0 },
        ],
        fmt_str: "\"%s\", REC->name",
    },
    EventDef {
        id: 624, cat: "power", name: "wakeup_event",
        fields: &[
            EvField { ty: "__data_loc char[]", name: "reason", off: 8, size: 4, signed: 0 },
            EvField { ty: "u64", name: "irq", off: 16, size: 8, signed: 0 },
            EvField { ty: "u64", name: "idle_ns", off: 24, size: 8, signed: 0 },
        ],
        fmt_str: "\"reason=%s irq=%llu idle_ns=%llu\", REC->reason, REC->irq, REC->idle_ns",
    },
    EventDef {
        id: 630, cat: "vmscan", name: "mm_vmscan_direct_reclaim_begin",
        fields: &[
            EvField { ty: "u64", name: "nr_pages", off: 8, size: 8, signed: 0 },
        ],
        fmt_str: "\"nr_pages=%llu\", REC->nr_pages",
    },
    EventDef {
        id: 631, cat: "vmscan", name: "mm_vmscan_direct_reclaim_end",
        fields: &[
            EvField { ty: "u64", name: "nr_reclaimed", off: 8, size: 8, signed: 0 },
        ],
        fmt_str: "\"nr_reclaimed=%llu\", REC->nr_reclaimed",
    },
    EventDef {
        id: 640, cat: "lock", name: "lock_acquire",
        fields: &[
            EvField { ty: "u32", name: "class_id", off: 8, size: 4, signed: 0 },
        ],
        fmt_str: "\"class_id=%u\", REC->class_id",
    },
    EventDef {
        id: 641, cat: "lock", name: "lock_contended",
        fields: &[
            EvField { ty: "u32", name: "class_id", off: 8, size: 4, signed: 0 },
            EvField { ty: "u64", name: "wait_ns", off: 16, size: 8, signed: 0 },
        ],
        fmt_str: "\"class_id=%u wait_ns=%llu\", REC->class_id, REC->wait_ns",
    },
    EventDef {
        id: 650, cat: "ipc", name: "ipc_causal_send",
        fields: &[
            EvField { ty: "u64", name: "corr_id", off: 8, size: 8, signed: 0 },
            EvField { ty: "u32", name: "peer_pid", off: 16, size: 4, signed: 0 },
            EvField { ty: "u64", name: "bytes", off: 24, size: 8, signed: 0 },
        ],
        fmt_str: "\"corr_id=%llu peer_pid=%u bytes=%llu\", REC->corr_id, REC->peer_pid, REC->bytes",
    },
    EventDef {
        id: 651, cat: "ipc", name: "ipc_causal_recv",
        fields: &[
            EvField { ty: "u64", name: "corr_id", off: 8, size: 8, signed: 0 },
            EvField { ty: "u32", name: "peer_pid", off: 16, size: 4, signed: 0 },
            EvField { ty: "u64", name: "bytes", off: 24, size: 8, signed: 0 },
        ],
        fmt_str: "\"corr_id=%llu peer_pid=%u bytes=%llu\", REC->corr_id, REC->peer_pid, REC->bytes",
    },
    EventDef {
        id: 660, cat: "binder", name: "binder_transaction",
        fields: &[
            EvField { ty: "u32", name: "debug_id", off: 8, size: 4, signed: 0 },
            EvField { ty: "int", name: "target_pid", off: 12, size: 4, signed: 1 },
        ],
        fmt_str: "\"transaction=%u dest_proc=%d\", REC->debug_id, REC->target_pid",
    },
];

fn make_ev_en_arr() -> (res: [AtomicU32Cell; NUM_EVENTS]) {
    [
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    ]
}

exec static EV_ENABLED: [AtomicU32Cell; NUM_EVENTS] = [
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0),
];

exec static INST_EV_ACTIVE: [AtomicU32Cell; NUM_EVENTS] = [
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0),
];
exec static INST_FUNC_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);

struct Probe {
    name: String,
    target: String,
    addr: u64,
    is_ret: bool,
    enabled: bool,
    hits: u64,
    filter: String,
    trigger: String,
}

#[derive(Clone, Copy)]
struct FuncStat { hits: u64, total_ns: u64 }

exec static STATS_CLASS: LockClass = LockClass::new("trace_stats");
exec static FUNC_STATS: SpinLock<[[FuncStat; NUM_TRACEABLE]; MAX_CPUS]> =
    SpinLock::new(&STATS_CLASS, [[FuncStat { hits: 0, total_ns: 0 }; NUM_TRACEABLE]; MAX_CPUS]);

exec static GRAPH_DEPTH: [AtomicU32Cell; MAX_CPUS] = [
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
];
exec static GRAPH_STACK_CLASS: LockClass = LockClass::new("trace_graph");
exec static GRAPH_STACK: SpinLock<[[u64; 64]; MAX_CPUS]> = SpinLock::new(&GRAPH_STACK_CLASS, [[0; 64]; MAX_CPUS]);
exec static LAST_FUNC_NS: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

struct TraceConfig {
    filter_names: Vec<String>,
    notrace_names: Vec<String>,
    ftrace_pids: Vec<u32>,
    event_pids: Vec<u32>,
    kprobes: Vec<Probe>,
    uprobes: Vec<Probe>,
    ev_filters: Vec<String>,
    ev_triggers: Vec<String>,
}

exec static CFG_CLASS: LockClass = LockClass::new("trace_cfg");
exec static CFG: SpinLock<TraceConfig> = SpinLock::new(
    &CFG_CLASS,
    TraceConfig {
        filter_names: Vec::new(), notrace_names: Vec::new(),
        ftrace_pids: Vec::new(), event_pids: Vec::new(),
        kprobes: Vec::new(), uprobes: Vec::new(),
        ev_filters: Vec::new(),
        ev_triggers: Vec::new(),
    },
);

struct TraceInstance {
    name: String,
    tracing_on: AtomicU32Cell,
    tracer_mode: AtomicU32Cell,
    buffer_kb: AtomicU32Cell,
    clock_mode: AtomicU32Cell,
    options_bits: AtomicU32Cell,
    cpumask: AtomicU64Cell,
    max_graph_depth: AtomicU32Cell,
    max_latency: AtomicU64Cell,
    ev_en: [AtomicU32Cell; NUM_EVENTS],
    rings: Vec<SpinLock<TraceRing>>,
}

exec static INST_RING_CLASS: LockClass = LockClass::new("trace_inst_ring");
exec static INST_CLASS: LockClass = LockClass::new("trace_instances");
exec static INSTANCES: SpinLock<Vec<Option<Box<TraceInstance>>>> =
    SpinLock::new(&INST_CLASS, Vec::new());

exec static STACK_MAX_ATOMIC: AtomicU64Cell = AtomicU64Cell::new(0);
exec static STACK_CLASS: LockClass = LockClass::new("trace_stack");
exec static STACK_STATE: SpinLock<StackState> = SpinLock::new(&STACK_CLASS, StackState::new());

fn cfg_ensure_events(cfg: &mut TraceConfig)
    ensures
        final(cfg).ev_filters@.len() >= NUM_EVENTS,
        final(cfg).ev_triggers@.len() >= NUM_EVENTS,
{
    while cfg.ev_filters.len() < NUM_EVENTS
        decreases NUM_EVENTS - cfg.ev_filters@.len(),
    {
        cfg.ev_filters.push(String::new());
    }
    while cfg.ev_triggers.len() < NUM_EVENTS
        invariant cfg.ev_filters@.len() >= NUM_EVENTS,
        decreases NUM_EVENTS - cfg.ev_triggers@.len(),
    {
        cfg.ev_triggers.push(String::new());
    }
}

fn popcount_u64(mut x: u64) -> (cnt: u32)
    ensures cnt <= 64,
{
    let mut c: u32 = 0;
    let mut i: u32 = 0;
    while i < 64 && x != 0
        invariant
            i <= 64,
            c <= i,
        decreases 64 - i,
    {
        if (x & 1) != 0 {
            c += 1;
        }
        x >>= 1;
        i += 1;
    }
    c
}

fn vec_u32_contains(v: &Vec<u32>, target: u32) -> (ok: bool) {
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_str_contains(v: &Vec<String>, target: &str) -> (ok: bool) {
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(),
        decreases v@.len() - i,
    {
        if str_eq(v[i].as_str(), target) {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_str_remove_eq(v: &mut Vec<String>, target: &str) {
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(),
        decreases v@.len() - i,
    {
        if str_eq(v[i].as_str(), target) {
            let _ = v.remove(i);
        } else {
            i += 1;
        }
    }
}

fn clone_string_vec(v: &Vec<String>) -> (res: Vec<String>) {
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(),
        decreases v@.len() - i,
    {
        out.push(String::from(v[i].as_str()));
        i += 1;
    }
    out
}

fn find_traceable(name: &str) -> (res: Option<usize>)
    ensures res matches Some(i) ==> i < NUM_TRACEABLE,
{
    let mut i: usize = 0;
    while i < NUM_TRACEABLE
        invariant i <= NUM_TRACEABLE,
        decreases NUM_TRACEABLE - i,
    {
        if str_eq(TRACEABLE_FUNCS[i], name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_ev_cat(cat: &str) -> (res: Option<usize>)
    ensures res matches Some(i) ==> i < 22,
{
    let cats = &EV_CATS;
    let n = cats.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == cats@.len(),
            n == 22,
        decreases n - i,
    {
        if str_eq(cats[i], cat) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_trace_opt(opt: &str) -> (res: Option<usize>)
    ensures res matches Some(i) ==> i < 24,
{
    let opts = &TRACE_OPT_NAMES;
    let n = opts.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == opts@.len(),
            n == 24,
        decreases n - i,
    {
        if str_eq(opts[i], opt) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_static_event(cat: &str, name: &str) -> (res: Option<usize>)
    ensures res matches Some(i) ==> i < NUM_EVENTS,
{
    let mut i: usize = 0;
    while i < NUM_EVENTS
        invariant i <= NUM_EVENTS,
        decreases NUM_EVENTS - i,
    {
        if str_eq(STATIC_EVENTS[i].cat, cat) && str_eq(STATIC_EVENTS[i].name, name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_probe_by_name(list: &Vec<Probe>, name: &str) -> (res: Option<usize>)
    ensures res matches Some(i) ==> i < list@.len(),
{
    let mut i: usize = 0;
    while i < list.len()
        invariant i <= list@.len(),
        decreases list@.len() - i,
    {
        if str_eq(list[i].name.as_str(), name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_inst_by_name(insts: &Vec<Option<Box<TraceInstance>>>, name: &str) -> (res: Option<usize>)
    ensures res matches Some(i) ==> i < insts@.len(),
{
    let mut i: usize = 0;
    while i < insts.len()
        invariant i <= insts@.len(),
        decreases insts@.len() - i,
    {
        if let Some(ref ti) = insts[i] {
            if str_eq(ti.name.as_str(), name) {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn inst_exists(inst: u8) -> (ok: bool) {
    if inst == 0 {
        return true;
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    idx < r.len() && r[idx].is_some()
}

fn inst_get_tracer_mode(inst: u8) -> (v: u32) {
    if inst == 0 {
        return TRACER_MODE.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.tracer_mode.load(); }
    }
    0
}

fn inst_get_tracing_on(inst: u8) -> (v: u32) {
    if inst == 0 {
        return TRACING_ON.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.tracing_on.load(); }
    }
    0
}

fn inst_get_cpumask(inst: u8) -> (v: u64) {
    if inst == 0 {
        return TRACE_CPUMASK.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.cpumask.load(); }
    }
    0xff
}

fn inst_get_clock_mode(inst: u8) -> (v: u32) {
    if inst == 0 {
        return TRACE_CLOCK_MODE.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.clock_mode.load(); }
    }
    0
}

fn inst_get_options_bits(inst: u8) -> (v: u32) {
    if inst == 0 {
        return TRACE_OPTIONS_BITS.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.options_bits.load(); }
    }
    0x00da_a301
}

fn inst_get_buffer_kb(inst: u8) -> (v: u32) {
    if inst == 0 {
        return BUFFER_SIZE_KB.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.buffer_kb.load(); }
    }
    1408
}

fn inst_get_max_graph_depth(inst: u8) -> (v: u32) {
    if inst == 0 {
        return MAX_GRAPH_DEPTH.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.max_graph_depth.load(); }
    }
    0
}

fn inst_get_max_latency(inst: u8) -> (v: u64) {
    if inst == 0 {
        return TRACING_MAX_LATENCY.load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.max_latency.load(); }
    }
    0
}

fn inst_get_ev_en(inst: u8, ei: usize) -> (v: u32) {
    if ei >= NUM_EVENTS {
        return 0;
    }
    if inst == 0 {
        return EV_ENABLED[ei].load();
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] { return ti.ev_en[ei].load(); }
    }
    0
}

fn inst_any_ev_en(inst: u8) -> (ok: bool) {
    if inst == 0 {
        let mut i: usize = 0;
        while i < NUM_EVENTS
            invariant i <= NUM_EVENTS,
            decreases NUM_EVENTS - i,
        {
            if EV_ENABLED[i].load() != 0 {
                return true;
            }
            i += 1;
        }
        return false;
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] {
            let mut i: usize = 0;
            while i < NUM_EVENTS
                invariant i <= NUM_EVENTS,
                decreases NUM_EVENTS - i,
            {
                if ti.ev_en[i].load() != 0 {
                    return true;
                }
                i += 1;
            }
        }
    }
    false
}

fn inst_cat_ev_en(inst: u8, cat: &str) -> (ok: bool) {
    if inst == 0 {
        let mut i: usize = 0;
        while i < NUM_EVENTS
            invariant i <= NUM_EVENTS,
            decreases NUM_EVENTS - i,
        {
            if str_eq(STATIC_EVENTS[i].cat, cat) && EV_ENABLED[i].load() != 0 {
                return true;
            }
            i += 1;
        }
        return false;
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] {
            let mut i: usize = 0;
            while i < NUM_EVENTS
                invariant i <= NUM_EVENTS,
                decreases NUM_EVENTS - i,
            {
                if str_eq(STATIC_EVENTS[i].cat, cat) && ti.ev_en[i].load() != 0 {
                    return true;
                }
                i += 1;
            }
        }
    }
    false
}

fn inst_clear_rings(inst: u8) {
    if inst == 0 {
        let mut c: usize = 0;
        while c < MAX_CPUS
            invariant c <= MAX_CPUS,
            decreases MAX_CPUS - c,
        {
            ROOT_CPU_RINGS[c].lock_irqsave().cur.clear();
            c += 1;
        }
        return;
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] {
            let mut c: usize = 0;
            while c < ti.rings.len()
                invariant c <= ti.rings@.len(),
                decreases ti.rings@.len() - c,
            {
                ti.rings[c].lock_irqsave().cur.clear();
                c += 1;
            }
        }
    }
}

fn inst_clear_cpu_ring(inst: u8, c: usize) {
    if c >= MAX_CPUS {
        return;
    }
    if inst == 0 {
        ROOT_CPU_RINGS[c].lock_irqsave().cur.clear();
        return;
    }
    let idx = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx < r.len() {
        if let Some(ref ti) = r[idx] {
            if c < ti.rings.len() {
                ti.rings[c].lock_irqsave().cur.clear();
            }
        }
    }
}

fn trace_recompute_mask() {
    let on = TRACING_ON.load() != 0 && FTRACE_ENABLED.load() != 0;
    let mut inst_ev = [0u32; NUM_EVENTS];
    let mut inst_func: u32 = 0;
    let mut any_inst_ev = false;
    if HAS_INSTANCES.load() != 0 {
        if let Some(insts) = INSTANCES.try_lock_irqsave() {
            let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
            let mut ii: usize = 0;
            while ii < r.len()
                invariant ii <= r@.len(),
                decreases r@.len() - ii,
            {
                if let Some(ref ti) = r[ii] {
                    if ti.tracing_on.load() != 0 {
                        if ti.tracer_mode.load() != TRACER_NOP {
                            inst_func = 1;
                        }
                        let mut ei: usize = 0;
                        while ei < NUM_EVENTS
                            invariant ei <= NUM_EVENTS,
                            decreases NUM_EVENTS - ei,
                        {
                            if ti.ev_en[ei].load() != 0 {
                                inst_ev[ei] = 1;
                                any_inst_ev = true;
                            }
                            ei += 1;
                        }
                    }
                }
                ii += 1;
            }
        }
    }
    INST_FUNC_ACTIVE.store(inst_func);
    let mut si: usize = 0;
    while si < NUM_EVENTS
        invariant si <= NUM_EVENTS,
        decreases NUM_EVENTS - si,
    {
        INST_EV_ACTIVE[si].store(inst_ev[si]);
        si += 1;
    }

    let mut m: u32 = 0;
    if (on && (TRACER_MODE.load() != TRACER_NOP || FUNC_PROFILE_EN.load() != 0)) || inst_func != 0 {
        m |= BIT_FUNC;
    }
    if (on && EV_ENABLED[0].load() != 0) || inst_ev[0] != 0 {
        m |= BIT_SYSCALL_OPENAT;
    }
    if (on && EV_ENABLED[8].load() != 0) || inst_ev[8] != 0 {
        m |= BIT_SCHED_SWITCH;
    }
    let mut any_ev = any_inst_ev;
    if !any_ev && on {
        let mut i: usize = 0;
        while i < NUM_EVENTS
            invariant i <= NUM_EVENTS,
            decreases NUM_EVENTS - i,
        {
            if EV_ENABLED[i].load() != 0 {
                any_ev = true;
                break;
            }
            i += 1;
        }
    }
    if any_ev {
        m |= BIT_EVENT_ANY;
    }
    if on {
        if let Some(cfg_g) = CFG.try_lock_irqsave() {
            let cfg = &*cfg_g;
            let klen = cfg.kprobes.len();
            let mut ki: usize = 0;
            while ki < klen
                invariant
                    ki <= klen,
                    klen == cfg.kprobes@.len(),
                decreases klen - ki,
            {
                if cfg.kprobes[ki].enabled {
                    m |= BIT_KPROBE;
                    break;
                }
                ki += 1;
            }
        }
    }
    let lock_on = (on && (EV_ENABLED[49].load() != 0 || EV_ENABLED[50].load() != 0))
        || inst_ev[49] != 0
        || inst_ev[50] != 0;
    sync::lockdep::lock_trace_set_enabled(lock_on);
    TRACE_HOT.mask.store(m);
}

fn trace_task_info() -> (res: (&'static str, u32, usize, u64)) {
    let cpu = crate::percpu::this_cpu();
    let clk = TRACE_CLOCK_MODE.load();
    let mono = crate::time::now_ns();
    let ns = select_trace_ts_ns(clk, mono, mono, crate::clock::counter());
    let (comm, pid) = if let Some(t) = crate::sched::try_current() {
        (t.name, t.id as u32)
    } else {
        ("swapper", 0)
    };
    (comm, pid, cpu, ns)
}

fn ring_write_slot(r: &mut TraceRing, idx: usize, seq: u64, bytes: &[u8]) {
    if idx < RING_CAP {
        let n = clamp_entry_len(bytes.len());
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n <= ENTRY_CAP,
                n <= bytes@.len(),
                idx < RING_CAP,
            decreases n - i,
        {
            r.slots[idx].buf[i] = bytes[i];
            i += 1;
        }
        r.slots[idx].len = n as u16;
        r.seqs[idx] = seq;
    }
}

fn trace_push_ring(lock: &SpinLock<TraceRing>, kb: u32, opts: u32, seq: u64, bytes: &[u8]) {
    let max_slots = calc_active_ring_slots(kb);
    let overwrite = (opts & (1 << 17)) != 0;
    if let Some(mut r) = lock.try_lock_irqsave() {
        let r_mut: &mut TraceRing = &mut *r;
        if r_mut.cur.snapshot_count() >= max_slots as u64 {
            if !overwrite {
                r_mut.dropped = r_mut.dropped.saturating_add(1);
            } else if r_mut.cur.head < u64::MAX {
                r_mut.overrun = r_mut.overrun.saturating_add(1);
                if r_mut.cur.pipe_read > r_mut.cur.head {
                    r_mut.cur.pipe_read = r_mut.cur.head;
                }
                let idx = r_mut.cur.push_step();
                ring_write_slot(r_mut, idx, seq, bytes);
            }
        } else if r_mut.cur.head < u64::MAX {
            if r_mut.cur.pipe_read > r_mut.cur.head {
                r_mut.cur.pipe_read = r_mut.cur.head;
            }
            let idx = r_mut.cur.push_step();
            ring_write_slot(r_mut, idx, seq, bytes);
        }
    }
}

fn trace_push_root_only(cpu: usize, seq: u64, bytes: &[u8]) {
    let c = cpu % MAX_CPUS;
    if !bytes.is_empty() && (TRACE_CPUMASK.load() & (1u64 << c)) != 0 {
        trace_push_ring(&ROOT_CPU_RINGS[c], BUFFER_SIZE_KB.load(), TRACE_OPTIONS_BITS.load(), seq, bytes);
        PIPE_WAKE_PENDING.store_relaxed(true);
    }
}

pub fn poll_pipe_wake() {
    if PIPE_WAKE_PENDING.load_relaxed()
        && PIPE_WAKE_PENDING.swap(false)
        && crate::sched::locks_held() == 0
    {
        PIPE_WQ.wake_all();
    }
}

fn trace_emit_root_and_wake(cpu: usize, seq: u64, bytes: &[u8]) {
    let c = cpu % MAX_CPUS;
    if !bytes.is_empty() && (TRACE_CPUMASK.load() & (1u64 << c)) != 0 {
        trace_push_ring(&ROOT_CPU_RINGS[c], BUFFER_SIZE_KB.load(), TRACE_OPTIONS_BITS.load(), seq, bytes);
        PIPE_WAKE_PENDING.store_relaxed(false);
        if crate::sched::locks_held() == 0 {
            PIPE_WQ.wake_all();
        }
    }
}

fn trace_ksyms() -> (res: Vec<(&'static str, u64)>) {
    let names: [&str; 21] = [
        "do_syscall",
        "do_sys_openat2",
        "vfs_open",
        "vfs_read",
        "vfs_write",
        "vfs_getattr",
        "vfs_statx",
        "vfs_readdir",
        "schedule",
        "scheduler_tick",
        "do_signal",
        "send_process_info",
        "timer_interrupt",
        "sleep_ns",
        "sys_bpf",
        "run_prog",
        "sys_perf_event_open",
        "sys_epoll_pwait",
        "trace_emit_event",
        "kprobe_handler",
        "oom_kill_process",
    ];
    let mut out: Vec<(&'static str, u64)> = Vec::new();
    let mut i: usize = 0;
    while i < 21
        invariant i <= 21,
        decreases 21 - i,
    {
        let (addr, _) = crate::module::arch_exec_op(
            crate::module::ArchExecOp::TraceKsymAddr,
            i as u64,
            0,
            0,
            &mut [],
            &[],
        );
        out.push((names[i], addr));
        i += 1;
    }
    out
}

fn format_func_entry(
    mode: u32,
    max_d: u32,
    mode_override: Option<bool>,
    name: &str,
    comm: &[u8],
    pid: u32,
    c: usize,
    ns: u64,
    prev_ns: u64,
    delta_ns: u64,
    buf: &mut [u8; ENTRY_CAP],
) -> (len: usize)
    requires c < MAX_CPUS,
{
    if mode == TRACER_GRAPH {
        let d = GRAPH_DEPTH[c].load();
        let mut p = lb_push_bytes(buf, 0, b" ");
        p = lb_push_dec_pad(buf, p, c as u64, 2, b' ');
        p = lb_push_bytes(buf, p, b") ");
        match mode_override {
            Some(true) => {
                if max_d != 0 && d >= max_d {
                    return 0;
                }
                if let Some(mut gs) = GRAPH_STACK.try_lock_irqsave() {
                    let gs_mut: &mut [[u64; 64]; MAX_CPUS] = &mut *gs;
                    if (d as usize) < 64 {
                        gs_mut[c][d as usize] = ns;
                    }
                }
                GRAPH_DEPTH[c].store(d.saturating_add(1));
                p = lb_push_bytes(buf, p, b"              |  ");
                let pad_n = if (d as usize) < 12 { (d as usize) * 2 } else { 24 };
                p = lb_push_pad(buf, p, b' ', pad_n);
                p = lb_push_bytes(buf, p, name.as_bytes());
                lb_push_bytes(buf, p, b"() {\n")
            }
            Some(false) => {
                if d == 0 {
                    return 0;
                }
                let nd = d - 1;
                GRAPH_DEPTH[c].store(nd);
                let idx_s = if (nd as usize) < 63 { nd as usize } else { 63 };
                let start_ns = match GRAPH_STACK.try_lock_irqsave() {
                    Some(gs) => gs[c][idx_s],
                    None => prev_ns,
                };
                let dur_ns = ns.saturating_sub(start_ns);
                if dur_ns > TRACING_MAX_LATENCY.load() {
                    TRACING_MAX_LATENCY.store(dur_ns);
                }
                p = lb_push_dec_pad(buf, p, dur_ns / 1000, 4, b' ');
                p = lb_push_bytes(buf, p, b".");
                p = lb_push_dec_pad(buf, p, dur_ns % 1000, 3, b'0');
                p = lb_push_bytes(buf, p, b" us   |  ");
                let pad_n = if (nd as usize) < 12 { (nd as usize) * 2 } else { 24 };
                p = lb_push_pad(buf, p, b' ', pad_n);
                p = lb_push_bytes(buf, p, b"} /* ");
                p = lb_push_bytes(buf, p, name.as_bytes());
                lb_push_bytes(buf, p, b" */\n")
            }
            None => {
                if max_d != 0 && d >= max_d {
                    return 0;
                }
                p = lb_push_dec_pad(buf, p, delta_ns / 1000, 4, b' ');
                p = lb_push_bytes(buf, p, b".");
                p = lb_push_dec_pad(buf, p, delta_ns % 1000, 3, b'0');
                p = lb_push_bytes(buf, p, b" us   |  ");
                let pad_n = if (d as usize) < 12 { (d as usize) * 2 } else { 24 };
                p = lb_push_pad(buf, p, b' ', pad_n);
                p = lb_push_bytes(buf, p, name.as_bytes());
                lb_push_bytes(buf, p, b"();\n")
            }
        }
    } else {
        let parent = if str_eq(name, "vfs_open") {
            "do_sys_openat2"
        } else if str_eq(name, "scheduler_tick") {
            "timer_irq"
        } else {
            "do_syscall"
        };
        let mut p = lb_push_ftrace_hdr(buf, comm, pid, c, ns);
        p = lb_push_bytes(buf, p, name.as_bytes());
        p = lb_push_bytes(buf, p, b" <-");
        p = lb_push_bytes(buf, p, parent.as_bytes());
        lb_push_bytes(buf, p, b"\n")
    }
}

fn trace_emit_func(name: &str, mode_override: Option<bool>) {
    let idx = match find_traceable(name) {
        Some(v) => v,
        None => return,
    };
    let fbits = FILTER_BITS.load();
    let nbits = NOTRACE_BITS.load();
    if (fbits == 0 || (fbits & (1u64 << idx)) != 0) && (nbits & (1u64 << idx)) == 0 {
        let (comm, pid, cpu, ns) = trace_task_info();
        let c = cpu % MAX_CPUS;
        let pid_ok = match CFG.try_lock_irqsave() {
            Some(cfg) => cfg.ftrace_pids.is_empty() || vec_u32_contains(&cfg.ftrace_pids, pid),
            None => true,
        };
        if pid_ok {
            let prev_ns = LAST_FUNC_NS[c].swap(ns);
            let delta_ns = if prev_ns != 0 && ns >= prev_ns { ns - prev_ns } else { 150 };
            if FUNC_PROFILE_EN.load() != 0 {
                if let Some(mut st) = FUNC_STATS.try_lock_irqsave() {
                    let st_mut: &mut [[FuncStat; NUM_TRACEABLE]; MAX_CPUS] = &mut *st;
                    st_mut[c][idx].hits = st_mut[c][idx].hits.saturating_add(1);
                    st_mut[c][idx].total_ns = st_mut[c][idx].total_ns.saturating_add(delta_ns);
                }
            }
            if delta_ns > TRACING_MAX_LATENCY.load() {
                TRACING_MAX_LATENCY.store(delta_ns);
            }
            let mut buf = [0u8; ENTRY_CAP];
            let mode = TRACER_MODE.load();
            let seq = TRACE_SEQ.fetch_add(1);
            if mode != TRACER_NOP && FTRACE_ENABLED.load() != 0 && TRACING_ON.load() != 0 {
                let max_d = MAX_GRAPH_DEPTH.load();
                let len = format_func_entry(
                    mode,
                    max_d,
                    mode_override,
                    name,
                    comm.as_bytes(),
                    pid,
                    c,
                    ns,
                    prev_ns,
                    delta_ns,
                    &mut buf,
                );
                if len > 0 && len <= ENTRY_CAP {
                    trace_emit_root_and_wake(c, seq, &buf[..len]);
                }
            }
            if INST_FUNC_ACTIVE.load_relaxed() != 0 {
                if let Some(insts) = INSTANCES.try_lock_irqsave() {
                    let insts_ref: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    let mut ii: usize = 0;
                    while ii < insts_ref.len()
                        invariant
                            ii <= insts_ref@.len(),
                            c < MAX_CPUS,
                            c < 64,
                        decreases insts_ref@.len() - ii,
                    {
                        if let Some(ref slot) = insts_ref[ii] {
                            let im = slot.tracer_mode.load();
                            if im != TRACER_NOP
                                && slot.tracing_on.load() != 0
                                && (slot.cpumask.load() & (1u64 << c)) != 0
                            {
                                let max_d = slot.max_graph_depth.load();
                                let len = format_func_entry(
                                    im,
                                    max_d,
                                    mode_override,
                                    name,
                                    comm.as_bytes(),
                                    pid,
                                    c,
                                    ns,
                                    prev_ns,
                                    delta_ns,
                                    &mut buf,
                                );
                                if len > 0 && len <= ENTRY_CAP && c < slot.rings.len() {
                                    trace_push_ring(
                                        &slot.rings[c],
                                        slot.buffer_kb.load(),
                                        slot.options_bits.load(),
                                        seq,
                                        &buf[..len],
                                    );
                                }
                            }
                        }
                        ii += 1;
                    }
                }
            }
        }
    }
}

#[inline(always)]
pub fn on_func(name: &str) {
    if TRACE_HOT.mask.load_relaxed() & BIT_FUNC == 0 { return; }
    trace_emit_func(name, None);
}

pub fn find_trace_event_id(id: u64) -> (res: Option<(usize, &'static str, &'static str)>) {
    let mut idx: usize = 0;
    while idx < NUM_EVENTS
        invariant idx <= NUM_EVENTS,
        decreases NUM_EVENTS - idx,
    {
        if STATIC_EVENTS[idx].id == id {
            return Some((idx, STATIC_EVENTS[idx].cat, STATIC_EVENTS[idx].name));
        }
        idx += 1;
    }
    None
}

fn find_bytes_sub(hay: &[u8], needle: &[u8]) -> (res: Option<usize>)
    ensures res matches Some(idx) ==> idx + needle@.len() <= hay@.len(),
{
    if needle.is_empty() || needle.len() > hay.len() {
        return None;
    }
    let limit = hay.len() - needle.len();
    let mut i: usize = 0;
    while i <= limit
        invariant
            needle@.len() >= 1,
            hay@.len() <= usize::MAX,
            i <= limit + 1,
            limit == hay@.len() - needle@.len(),
        decreases limit + 1 - i,
    {
        if bytes_eq(&hay[i..i + needle.len()], needle) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn trim_quotes_bytes(b: &[u8]) -> (out: &[u8]) {
    let mut s: usize = 0;
    let mut e: usize = b.len();
    while s < e && (b[s] == b'"' || b[s] == b'\'')
        invariant s <= e <= b@.len(),
        decreases e - s,
    {
        s += 1;
    }
    while e > s && (b[e - 1] == b'"' || b[e - 1] == b'\'')
        invariant s <= e <= b@.len(),
        decreases e - s,
    {
        e -= 1;
    }
    &b[s..e]
}

fn trim_trailing_comma(b: &[u8]) -> (out: &[u8]) {
    let mut e = b.len();
    while e > 0 && b[e - 1] == b','
        invariant e <= b@.len(),
        decreases e,
    {
        e -= 1;
    }
    &b[..e]
}

fn parse_i64_dec_or_hex(b: &[u8]) -> (res: Option<i64>) {
    if bytes_starts_with(b, b"0x") && b.len() >= 2 {
        match parse_u64_hex(&b[2..]) {
            Some(v) => Some(v as i64),
            None => None,
        }
    } else {
        parse_i64_dec(b)
    }
}

spec fn is_ascii_ws_spec(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

fn is_ascii_ws(c: u8) -> (ok: bool)
    ensures ok == is_ascii_ws_spec(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

fn eval_filter_term(term_raw: &[u8], fields: &[u8], comm: &[u8], pid: u32) -> (ok: bool) {
    let t = bytes_trim(term_raw);
    if t.is_empty() {
        return true;
    }
    let (op_code, lhs_raw, rhs_raw): (u8, &[u8], &[u8]) = if let Some(p) = find_bytes_sub(t, b"==") {
        if t.len() >= 2 && p <= t.len() - 2 { (0u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 2..])) } else { return false; }
    } else if let Some(p) = find_bytes_sub(t, b"!=") {
        if t.len() >= 2 && p <= t.len() - 2 { (1u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 2..])) } else { return false; }
    } else if let Some(p) = find_bytes_sub(t, b"<=") {
        if t.len() >= 2 && p <= t.len() - 2 { (3u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 2..])) } else { return false; }
    } else if let Some(p) = find_bytes_sub(t, b">=") {
        if t.len() >= 2 && p <= t.len() - 2 { (5u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 2..])) } else { return false; }
    } else if let Some(p) = find_bytes_sub(t, b"<") {
        if t.len() >= 1 && p <= t.len() - 1 { (2u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 1..])) } else { return false; }
    } else if let Some(p) = find_bytes_sub(t, b">") {
        if t.len() >= 1 && p <= t.len() - 1 { (4u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 1..])) } else { return false; }
    } else if let Some(p) = find_bytes_sub(t, b"~") {
        if t.len() >= 1 && p <= t.len() - 1 { (6u8, bytes_trim(&t[..p]), bytes_trim(&t[p + 1..])) } else { return false; }
    } else {
        return false;
    };

    if bytes_eq(lhs_raw, b"common_pid") || bytes_eq(lhs_raw, b"pid") {
        let rhs_i = match parse_i64_dec(trim_quotes_bytes(rhs_raw)) {
            Some(v) => v,
            None => 0,
        };
        let mut fv = pid as i64;
        let mut i: usize = 0;
        while i < fields.len()
            invariant i <= fields@.len(),
            decreases fields@.len() - i,
        {
            let _prev_i = i;
            while i < fields.len() && is_ascii_ws(fields[i])
                invariant _prev_i <= i <= fields@.len(),
                decreases fields@.len() - i,
            {
                i += 1;
            }
            let start = i;
            while i < fields.len() && !is_ascii_ws(fields[i])
                invariant
                    _prev_i <= start <= i <= fields@.len(),
                    (i == _prev_i ==> (i < fields@.len() && !is_ascii_ws_spec(fields[i as int]))),
                decreases fields@.len() - i,
            {
                i += 1;
            }
            let tok = &fields[start..i];
            if bytes_starts_with(tok, b"pid=") && tok.len() >= 4 {
                if let Some(v) = parse_i64_dec(trim_trailing_comma(&tok[4..])) {
                    fv = v;
                    break;
                }
            } else if bytes_starts_with(tok, b"common_pid=") && tok.len() >= 11 {
                if let Some(v) = parse_i64_dec(trim_trailing_comma(&tok[11..])) {
                    fv = v;
                    break;
                }
            }
        }
        return op_code <= 5 && eval_pred_i64(fv, op_code, rhs_i);
    }

    let mut val_slice: &[u8] = &[];
    let mut fi: usize = 0;
    while fi < fields.len()
        invariant fi <= fields@.len(),
        decreases fields@.len() - fi,
    {
        let _prev_fi = fi;
        while fi < fields.len() && (is_ascii_ws(fields[fi]) || fields[fi] == b',')
            invariant _prev_fi <= fi <= fields@.len(),
            decreases fields@.len() - fi,
        {
            fi += 1;
        }
        let start = fi;
        while fi < fields.len() && !is_ascii_ws(fields[fi]) && fields[fi] != b','
            invariant
                _prev_fi <= start <= fi <= fields@.len(),
                (fi == _prev_fi ==> (fi < fields@.len() && !is_ascii_ws_spec(fields[fi as int]) && fields[fi as int] != b',')),
            decreases fields@.len() - fi,
        {
            fi += 1;
        }
        let tok = &fields[start..fi];
        let sep_opt = match find_bytes_sub(tok, b"=") {
            Some(p) => Some(p),
            None => find_bytes_sub(tok, b":"),
        };
        if let Some(p) = sep_opt {
            if bytes_eq(bytes_trim(&tok[..p]), lhs_raw) {
                val_slice = trim_quotes_bytes(bytes_trim(&tok[p + 1..]));
                break;
            }
        }
    }
    if val_slice.is_empty() && bytes_eq(lhs_raw, b"comm") {
        val_slice = comm;
    }
    let rhs_c = trim_quotes_bytes(rhs_raw);
    if op_code == 6 {
        glob_match_bytes(rhs_c, val_slice)
    } else if let (Some(lv), Some(rv)) = (parse_i64_dec_or_hex(val_slice), parse_i64_dec_or_hex(rhs_c)) {
        eval_pred_i64(lv, op_code, rv)
    } else if op_code == 0 {
        bytes_eq(val_slice, rhs_c)
    } else if op_code == 1 {
        !bytes_eq(val_slice, rhs_c)
    } else {
        false
    }
}

fn eval_filter_or_clause(clause_raw: &[u8], fields: &[u8], comm: &[u8], pid: u32) -> (ok: bool) {
    let clause = bytes_trim(clause_raw);
    let mut pos: usize = 0;
    while pos <= clause.len()
        invariant pos <= clause@.len() + 1,
        decreases clause@.len() + 1 - pos,
    {
        let next = match find_bytes_sub(&clause[pos..], b"&&") {
            Some(off) => pos + off,
            None => clause.len(),
        };
        if !eval_filter_term(&clause[pos..next], fields, comm, pid) {
            return false;
        }
        if next >= clause.len() {
            break;
        }
        pos = next + 2;
    }
    true
}

fn eval_ev_filter_expr(expr_raw: &[u8], fields: &[u8], comm: &[u8], pid: u32) -> (ok: bool) {
    let expr = bytes_trim(expr_raw);
    if expr.is_empty() || bytes_eq(expr, b"none") || bytes_eq(expr, b"0") {
        return true;
    }
    let mut pos: usize = 0;
    while pos <= expr.len()
        invariant pos <= expr@.len() + 1,
        decreases expr@.len() + 1 - pos,
    {
        let next = match find_bytes_sub(&expr[pos..], b"||") {
            Some(off) => pos + off,
            None => expr.len(),
        };
        if eval_filter_or_clause(&expr[pos..next], fields, comm, pid) {
            return true;
        }
        if next >= expr.len() {
            break;
        }
        pos = next + 2;
    }
    false
}

fn run_ev_triggers(trig_s: &str) {
    let tb = trig_s.as_bytes();
    let mut start: usize = 0;
    while start < tb.len()
        invariant start <= tb@.len(),
        decreases tb@.len() - start,
    {
        let mut end = start;
        while end < tb.len() && tb[end] != b'\n'
            invariant start <= end <= tb@.len(),
            decreases tb@.len() - end,
        {
            end += 1;
        }
        let line = bytes_trim(&tb[start..end]);
        if !line.is_empty() {
            let colon = find_bytes_sub(line, b":");
            let base = match colon {
                Some(c) => &line[..c],
                None => line,
            };
            if bytes_eq(base, b"traceon") {
                TRACING_ON.store(1);
                trace_recompute_mask();
            } else if bytes_eq(base, b"traceoff") {
                TRACING_ON.store(0);
                trace_recompute_mask();
            } else if bytes_eq(base, b"stacktrace") {
                sample_stack();
            } else if bytes_eq(base, b"enable_event") || bytes_eq(base, b"disable_event") {
                let ev_val: u32 = if bytes_eq(base, b"enable_event") { 1 } else { 0 };
                if let Some(c1) = colon {
                    let rest = &line[c1 + 1..];
                    if let Some(c2) = find_bytes_sub(rest, b":") {
                        let cat_b = &rest[..c2];
                        let after = &rest[c2 + 1..];
                        let ev_b = match find_bytes_sub(after, b":") {
                            Some(c3) => &after[..c3],
                            None => after,
                        };
                        let mut idx: usize = 0;
                        while idx < NUM_EVENTS
                            invariant idx <= NUM_EVENTS,
                            decreases NUM_EVENTS - idx,
                        {
                            if bytes_eq(STATIC_EVENTS[idx].cat.as_bytes(), cat_b)
                                && bytes_eq(STATIC_EVENTS[idx].name.as_bytes(), ev_b)
                            {
                                EV_ENABLED[idx].store(ev_val);
                            }
                            idx += 1;
                        }
                        trace_recompute_mask();
                    }
                }
            }
        }
        if end >= tb.len() {
            break;
        }
        start = end + 1;
    }
}

fn prepare_trace_line(
    ev_idx: usize,
    comm: &str,
    pid: u32,
    cpu: usize,
    ns: u64,
    name: &str,
    fields: &str,
    buf: &mut [u8; ENTRY_CAP],
) -> (res: Option<(usize, u64, String, bool)>)
    requires
        ev_idx < NUM_EVENTS,
    ensures
        res matches Some((p, _, _, _)) ==> p <= ENTRY_CAP,
{
    let root_en = EV_ENABLED[ev_idx].load() != 0 && TRACING_ON.load() != 0;
    let has_inst = INST_EV_ACTIVE[ev_idx].load_relaxed() != 0;
    if !root_en && !has_inst {
        return None;
    }
    let mut pass = true;
    let mut trig = String::new();
    if let Some(cfg_g) = CFG.try_lock_irqsave() {
        let cfg = &*cfg_g;
        if !cfg.event_pids.is_empty() && !vec_u32_contains(&cfg.event_pids, pid) {
            pass = false;
        }
        if pass && ev_idx < cfg.ev_filters.len() && !cfg.ev_filters[ev_idx].is_empty() {
            pass = eval_ev_filter_expr(
                cfg.ev_filters[ev_idx].as_str().as_bytes(),
                fields.as_bytes(),
                comm.as_bytes(),
                pid,
            );
        }
        if pass && ev_idx < cfg.ev_triggers.len() && !cfg.ev_triggers[ev_idx].is_empty() {
            trig = String::from(cfg.ev_triggers[ev_idx].as_str());
        }
    }
    if !pass {
        return None;
    }
    let mut p = lb_push_ftrace_hdr(buf, comm.as_bytes(), pid, cpu % MAX_CPUS, ns);
    p = lb_push_bytes(buf, p, name.as_bytes());
    p = lb_push_bytes(buf, p, b": ");
    p = lb_push_bytes(buf, p, fields.as_bytes());
    p = lb_push_bytes(buf, p, b"\n");
    let seq = TRACE_SEQ.fetch_add(1);
    if has_inst && p <= ENTRY_CAP {
        let c = cpu % MAX_CPUS;
        if let Some(insts) = INSTANCES.try_lock_irqsave() {
            let insts_ref: &Vec<Option<Box<TraceInstance>>> = &*insts;
            let mut ii: usize = 0;
            while ii < insts_ref.len()
                invariant
                    ii <= insts_ref@.len(),
                    c < MAX_CPUS,
                    c < 64,
                    p <= ENTRY_CAP,
                    ev_idx < NUM_EVENTS,
                decreases insts_ref@.len() - ii,
            {
                if let Some(ref slot) = insts_ref[ii] {
                    if ev_idx < slot.ev_en.len() && slot.ev_en[ev_idx].load() != 0
                        && slot.tracing_on.load() != 0
                        && (slot.cpumask.load() & (1u64 << c)) != 0
                        && c < slot.rings.len()
                    {
                        trace_push_ring(
                            &slot.rings[c],
                            slot.buffer_kb.load(),
                            slot.options_bits.load(),
                            seq,
                            &buf[..p],
                        );
                    }
                }
                ii += 1;
            }
        }
    }
    if p <= ENTRY_CAP {
        Some((p, seq, trig, root_en))
    } else {
        None
    }
}

pub fn emit_trace_event(cat: &str, name: &str, fields: &str) {
    let ev_idx = match find_static_event(cat, name) {
        Some(v) => v,
        None => return,
    };
    let ev_id = STATIC_EVENTS[ev_idx].id;
    let (comm, pid, cpu, ns) = trace_task_info();
    if ev_id == 400 || ev_id == 401 || ev_id == 402 {
        crate::anon::perf_record_event(crate::anon::PERF_TYPE_SOFTWARE, crate::anon::PERF_COUNT_SW_PAGE_FAULTS, cpu, pid, &[]);
    }
    let mut buf = [0u8; ENTRY_CAP];
    if let Some((p, seq, trig, root_en)) = prepare_trace_line(ev_idx, comm, pid, cpu, ns, name, fields, &mut buf) {
        if root_en {
            trace_emit_root_and_wake(cpu, seq, &buf[..p]);
            if !trig.is_empty() {
                run_ev_triggers(trig.as_str());
            }
        }
    }
    if crate::sched::locks_held() == 0 {
        crate::anon::perf_record_event(crate::anon::PERF_TYPE_TRACEPOINT, ev_id, cpu, pid, fields.as_bytes());
        let mut ctx = [0u8; 256];
        let fb = fields.as_bytes();
        let n = if fb.len() < 256 { fb.len() } else { 256 };
        let mut ci: usize = 0;
        while ci < n
            invariant ci <= n <= 256 && n <= fb@.len(),
            decreases n - ci,
        {
            ctx[ci] = fb[ci];
            ci += 1;
        }
        dispatch_trace_bpf_hooks(crate::bpf::BPF_PROG_TYPE_TRACEPOINT, ev_id, &mut ctx);
    }
}

fn emit_trace_event_nowake(cat: &str, name: &str, fields: &str) {
    let ev_idx = match find_static_event(cat, name) {
        Some(v) => v,
        None => return,
    };
    let (comm, pid, cpu, ns) = trace_task_info();
    let mut buf = [0u8; ENTRY_CAP];
    if let Some((p, seq, _, root_en)) = prepare_trace_line(ev_idx, comm, pid, cpu, ns, name, fields, &mut buf) {
        if root_en {
            trace_push_root_only(cpu, seq, &buf[..p]);
        }
    }
}

fn push_octal_alt(out: &mut String, mut v: u64) {
    if v == 0 {
        out.push('0');
        return;
    }
    out.push_str("0o");
    let mut digits = [0u8; 24];
    let mut len: usize = 0;
    while v > 0 && len < 24
        invariant len <= 24,
        decreases v,
    {
        proof {
            assert((v & 7u64) <= 7u64) by (bit_vector);
            assert(v > 0 ==> (v >> 3u64) < v) by (bit_vector);
        }
        digits[len] = b'0' + ((v & 7) as u8);
        len += 1;
        v >>= 3;
    }
    while len > 0
        invariant len <= 24,
        decreases len,
    {
        len -= 1;
        out.push(digits[len] as char);
    }
}

fn push_hex_alt_i32(out: &mut String, v: i32) {
    if v == 0 {
        out.push('0');
    } else {
        out.push_str("0x");
        push_hex_u64(out, v as u32 as u64);
    }
}

fn push_hex_alt_u32(out: &mut String, v: u32) {
    if v == 0 {
        out.push('0');
    } else {
        out.push_str("0x");
        push_hex_u64(out, v as u64);
    }
}

#[inline(always)]
pub fn on_openat(dfd: i32, path: &str, flags: u32, mode: u32) {
    let mask = TRACE_HOT.mask.load_relaxed();
    if mask & (BIT_FUNC | BIT_SYSCALL_OPENAT | BIT_KPROBE) == 0 { return; }
    if mask & BIT_FUNC != 0 {
        trace_emit_func("do_sys_openat2", None);
        trace_emit_func("vfs_open", None);
    }
    if mask & BIT_SYSCALL_OPENAT != 0 {
        let mut fields = String::from("dfd=");
        push_hex_alt_i32(&mut fields, dfd);
        fields.push_str(" filename=\"");
        fields.push_str(path);
        fields.push_str("\" flags=");
        push_hex_alt_u32(&mut fields, flags);
        fields.push_str(" mode=");
        push_octal_alt(&mut fields, mode as u64);
        emit_trace_event("syscalls", "sys_enter_openat", fields.as_str());
    }
    if mask & BIT_KPROBE != 0 {
        let (comm, pid, cpu, ns) = trace_task_info();
        let mut fired: Vec<(u64, u64)> = Vec::new();
        if let Some(mut cfg) = CFG.try_lock_irqsave() {
            let kps: &mut Vec<Probe> = &mut cfg.kprobes;
            let mut idx: usize = 0;
            while idx < kps.len()
                invariant idx <= kps@.len(),
                decreases kps@.len() - idx,
            {
                let en = kps[idx].enabled;
                let tgt_ok = str_eq(kps[idx].target.as_str(), "do_sys_openat2")
                    || str_eq(kps[idx].target.as_str(), "vfs_open")
                    || str_eq(kps[idx].target.as_str(), "do_syscall");
                if en && tgt_ok {
                    kps[idx].hits = kps[idx].hits.saturating_add(1);
                    let mut buf = [0u8; ENTRY_CAP];
                    let mut l = lb_push_ftrace_hdr(&mut buf, comm.as_bytes(), pid, cpu % MAX_CPUS, ns);
                    l = lb_push_bytes(&mut buf, l, kps[idx].name.as_str().as_bytes());
                    l = lb_push_bytes(&mut buf, l, b": (");
                    l = lb_push_bytes(&mut buf, l, kps[idx].target.as_str().as_bytes());
                    l = lb_push_bytes(&mut buf, l, if kps[idx].is_ret { b" <-do_syscall)\n" } else { b"+0x0/0x80)\n" });
                    if l <= ENTRY_CAP {
                        trace_emit_root_and_wake(cpu, TRACE_SEQ.fetch_add(1), &buf[..l]);
                    }
                    if let Some(eid) = probe_event_id(true, idx) {
                        fired.push((eid, kps[idx].addr));
                    }
                }
                idx += 1;
            }
        }
        let mut fi: usize = 0;
        while fi < fired.len()
            invariant fi <= fired@.len(),
            decreases fired@.len() - fi,
        {
            let (eid, addr) = fired[fi];
            let mut ctx = [0u8; 272];
            let ab = u64_to_le(addr);
            let mut bi: usize = 0;
            while bi < 8
                invariant bi <= 8,
                decreases 8 - bi,
            {
                ctx[bi] = ab[bi];
                bi += 1;
            }
            dispatch_trace_bpf_hooks(crate::bpf::BPF_PROG_TYPE_KPROBE, eid, &mut ctx);
            fi += 1;
        }
    }
}

#[inline(always)]
pub fn on_sched_switch(prev_name: &str, prev_pid: u32, next_name: &str, next_pid: u32) {
    crate::anon::perf_record_event(crate::anon::PERF_TYPE_SOFTWARE, crate::anon::PERF_COUNT_SW_CONTEXT_SWITCHES, crate::percpu::this_cpu(), prev_pid, &[]);
    let mask = TRACE_HOT.mask.load();
    if mask & (BIT_FUNC | BIT_SCHED_SWITCH | BIT_KPROBE) == 0 { return; }
    if mask & BIT_FUNC != 0 { trace_emit_func("schedule", None); }
    let cpu = crate::percpu::this_cpu();
    let ns = crate::time::now_ns();
    if mask & BIT_SCHED_SWITCH != 0 {
        let mut buf = [0u8; ENTRY_CAP];
        let mut l = lb_push_ftrace_hdr(&mut buf, prev_name.as_bytes(), prev_pid, cpu % MAX_CPUS, ns);
        l = lb_push_bytes(&mut buf, l, b"sched_switch: prev_comm=");
        l = lb_push_bytes(&mut buf, l, prev_name.as_bytes());
        l = lb_push_bytes(&mut buf, l, b" prev_pid=");
        l = lb_push_dec_pad(&mut buf, l, prev_pid as u64, 1, b' ');
        l = lb_push_bytes(&mut buf, l, b" prev_prio=120 prev_state=S ==> next_comm=");
        l = lb_push_bytes(&mut buf, l, next_name.as_bytes());
        l = lb_push_bytes(&mut buf, l, b" next_pid=");
        l = lb_push_dec_pad(&mut buf, l, next_pid as u64, 1, b' ');
        l = lb_push_bytes(&mut buf, l, b" next_prio=120\n");
        let seq = TRACE_SEQ.fetch_add(1);
        if EV_ENABLED[8].load() != 0 && TRACING_ON.load() != 0 && l <= ENTRY_CAP {
            trace_emit_root_and_wake(cpu, seq, &buf[..l]);
        }
        if INST_EV_ACTIVE[8].load_relaxed() != 0 && l <= ENTRY_CAP {
            let c = cpu % MAX_CPUS;
            if let Some(insts) = INSTANCES.try_lock_irqsave() {
                let insts_ref: &Vec<Option<Box<TraceInstance>>> = &*insts;
                let mut ii: usize = 0;
                while ii < insts_ref.len()
                    invariant
                        ii <= insts_ref@.len(),
                        l <= ENTRY_CAP,
                    decreases insts_ref@.len() - ii,
                {
                    if let Some(ref slot) = insts_ref[ii] {
                        if slot.ev_en[8].load() != 0 && slot.tracing_on.load() != 0 && c < slot.rings.len() {
                            trace_push_ring(&slot.rings[c], slot.buffer_kb.load(), slot.options_bits.load(), seq, &buf[..l]);
                        }
                    }
                    ii += 1;
                }
            }
        }
    }
    if mask & BIT_KPROBE != 0 {
        if let Some(mut cfg) = CFG.try_lock_irqsave() {
            let kps: &mut Vec<Probe> = &mut cfg.kprobes;
            let mut idx: usize = 0;
            while idx < kps.len()
                invariant idx <= kps@.len(),
                decreases kps@.len() - idx,
            {
                if kps[idx].enabled && str_eq(kps[idx].target.as_str(), "schedule") {
                    kps[idx].hits = kps[idx].hits.saturating_add(1);
                    let mut buf = [0u8; ENTRY_CAP];
                    let mut l = lb_push_ftrace_hdr(&mut buf, prev_name.as_bytes(), prev_pid, cpu % MAX_CPUS, ns);
                    l = lb_push_bytes(&mut buf, l, kps[idx].name.as_str().as_bytes());
                    l = lb_push_bytes(&mut buf, l, b": (schedule+0x0/0x80)\n");
                    if l <= ENTRY_CAP {
                        trace_emit_root_and_wake(cpu, TRACE_SEQ.fetch_add(1), &buf[..l]);
                    }
                }
                idx += 1;
            }
        }
    }
}

#[inline(always)]
pub fn on_signal_generate(sig: u32, errno: i32, code: i32, comm_fn: impl FnOnce() -> String, pid: u32, grp: i32, res: i32)
    requires comm_fn.requires(()),
{
    if TRACE_HOT.mask.load() & BIT_EVENT_ANY == 0 { return; }
    let comm = comm_fn();
    let mut fields = String::from("sig=");
    push_dec_u64(&mut fields, sig as u64);
    fields.push_str(" errno=");
    push_dec_i64(&mut fields, errno as i64);
    fields.push_str(" code=");
    push_dec_i64(&mut fields, code as i64);
    fields.push_str(" comm=");
    if comm.is_empty() {
        fields.push('?');
    } else {
        fields.push_str(comm.as_str());
    }
    fields.push_str(" pid=");
    push_dec_u64(&mut fields, pid as u64);
    fields.push_str(" grp=");
    push_dec_i64(&mut fields, grp as i64);
    fields.push_str(" res=");
    push_dec_i64(&mut fields, res as i64);
    emit_trace_event("signal", "signal_generate", fields.as_str());
}

#[inline(always)]
pub(crate) fn fast_ev_active(idx: usize) -> bool {
    if (TRACE_HOT.mask.load_relaxed() & BIT_EVENT_ANY) == 0 {
        return false;
    }
    if idx < NUM_EVENTS {
        if (EV_ENABLED[idx].load_relaxed() != 0 && TRACING_ON.load_relaxed() != 0)
            || INST_EV_ACTIVE[idx].load_relaxed() != 0
        {
            return true;
        }
    }
    false
}

#[inline(always)]
pub fn on_sched_waking(comm: &str, pid: u32, prio: i32, target_cpu: usize) {
    if !fast_ev_active(33) { return; }
    let mut f = String::from("comm=");
    f.push_str(comm);
    f.push_str(" pid=");
    push_dec_u64(&mut f, pid as u64);
    f.push_str(" prio=");
    push_dec_i64(&mut f, prio as i64);
    f.push_str(" target_cpu=");
    push_dec_u64(&mut f, target_cpu as u64);
    emit_trace_event_nowake("sched", "sched_waking", f.as_str());
}

#[inline(always)]
pub fn on_sched_migrate_task(comm: &str, pid: u32, orig_cpu: usize, dest_cpu: usize) {
    if !fast_ev_active(34) { return; }
    let mut f = String::from("comm=");
    f.push_str(comm);
    f.push_str(" pid=");
    push_dec_u64(&mut f, pid as u64);
    f.push_str(" orig_cpu=");
    push_dec_u64(&mut f, orig_cpu as u64);
    f.push_str(" dest_cpu=");
    push_dec_u64(&mut f, dest_cpu as u64);
    emit_trace_event_nowake("sched", "sched_migrate_task", f.as_str());
}

#[inline(always)]
pub fn on_sched_stat_runtime(comm: &str, pid: u32, runtime_ns: u64, vruntime: u64) {
    if !fast_ev_active(35) { return; }
    let mut f = String::from("comm=");
    f.push_str(comm);
    f.push_str(" pid=");
    push_dec_u64(&mut f, pid as u64);
    f.push_str(" runtime=");
    push_dec_u64(&mut f, runtime_ns);
    f.push_str(" vruntime=");
    push_dec_u64(&mut f, vruntime);
    emit_trace_event_nowake("sched", "sched_stat_runtime", f.as_str());
}

#[inline(always)]
pub fn on_sched_blocked_reason(pid: u32, caller_pc: u64, iowait: bool) {
    if !fast_ev_active(36) { return; }
    let mut f = String::from("pid=");
    push_dec_u64(&mut f, pid as u64);
    f.push_str(" iowait=");
    f.push(if iowait { '1' } else { '0' });
    f.push_str(" caller=0x");
    push_hex_u64(&mut f, caller_pc);
    emit_trace_event_nowake("sched", "sched_blocked_reason", f.as_str());
}

#[inline(always)]
pub fn on_sched_util_clamp(pid: u32, umin: u32, umax: u32) {
    if !fast_ev_active(37) { return; }
    let mut f = String::from("pid=");
    push_dec_u64(&mut f, pid as u64);
    f.push_str(" util_min=");
    push_dec_u64(&mut f, umin as u64);
    f.push_str(" util_max=");
    push_dec_u64(&mut f, umax as u64);
    emit_trace_event_nowake("sched", "sched_util_clamp", f.as_str());
}

#[inline(always)]
pub fn on_sched_pelt_se(pid: u32, util_avg: u32, util_est: u32, cpu_id: usize) {
    if !fast_ev_active(38) { return; }
    let mut f = String::from("cpu=");
    push_dec_u64(&mut f, cpu_id as u64);
    f.push_str(" util_avg=");
    push_dec_u64(&mut f, util_avg as u64);
    f.push_str(" util_est=");
    push_dec_u64(&mut f, util_est as u64);
    f.push_str(" pid=");
    push_dec_u64(&mut f, pid as u64);
    emit_trace_event_nowake("sched", "sched_pelt_se", f.as_str());
}

#[inline(always)]
pub fn on_irq_entry(irq: u32) {
    if !fast_ev_active(39) { return; }
    let mut f = String::from("irq=");
    push_dec_u64(&mut f, irq as u64);
    emit_trace_event("irq", "irq_handler_entry", f.as_str());
}

#[inline(always)]
pub fn on_irq_exit(irq: u32, handled: bool) {
    if !fast_ev_active(40) { return; }
    let mut f = String::from("irq=");
    push_dec_u64(&mut f, irq as u64);
    f.push_str(" ret=");
    f.push(if handled { '1' } else { '0' });
    emit_trace_event("irq", "irq_handler_exit", f.as_str());
}

#[inline(always)]
pub fn on_hrtimer_expire(seq: u64, now_ns: u64) {
    if !fast_ev_active(41) { return; }
    let mut f = String::from("hrtimer=");
    push_dec_u64(&mut f, seq);
    f.push_str(" now=");
    push_dec_u64(&mut f, now_ns);
    emit_trace_event("timer", "hrtimer_expire_entry", f.as_str());
}

#[inline(always)]
pub fn on_cpu_idle(state: u32, cpu_id: usize) {
    if !fast_ev_active(42) { return; }
    let mut f = String::from("state=");
    push_dec_u64(&mut f, state as u64);
    f.push_str(" cpu_id=");
    push_dec_u64(&mut f, cpu_id as u64);
    emit_trace_event("power", "cpu_idle", f.as_str());
}

#[inline(always)]
pub fn on_cpu_frequency(state_khz: u64, cpu_id: usize) {
    if !fast_ev_active(43) { return; }
    let mut f = String::from("state=");
    push_dec_u64(&mut f, state_khz);
    f.push_str(" cpu_id=");
    push_dec_u64(&mut f, cpu_id as u64);
    emit_trace_event_nowake("power", "cpu_frequency", f.as_str());
}

#[inline(always)]
pub fn on_wakeup_source(activate: bool, name: &str) {
    let idx = if activate { 44 } else { 45 };
    if !fast_ev_active(idx) { return; }
    let mut f = String::from("name=");
    f.push_str(name);
    emit_trace_event("power", if activate { "wakeup_source_activate" } else { "wakeup_source_deactivate" }, f.as_str());
}

#[inline(always)]
pub fn on_wakeup_event(reason: &str, irq: u64, idle_ns: u64) {
    if !fast_ev_active(46) { return; }
    let mut f = String::from("reason=");
    f.push_str(reason);
    f.push_str(" irq=");
    push_dec_u64(&mut f, irq);
    f.push_str(" idle_ns=");
    push_dec_u64(&mut f, idle_ns);
    emit_trace_event("power", "wakeup_event", f.as_str());
}

#[inline(always)]
pub fn on_direct_reclaim(begin: bool, pages: u64) {
    let idx = if begin { 47 } else { 48 };
    if !fast_ev_active(idx) { return; }
    let mut f = String::from(if begin { "nr_pages=" } else { "nr_reclaimed=" });
    push_dec_u64(&mut f, pages);
    emit_trace_event(
        "vmscan",
        if begin { "mm_vmscan_direct_reclaim_begin" } else { "mm_vmscan_direct_reclaim_end" },
        f.as_str(),
    );
}

exec static IN_LOCK_TRACE: crate::percpu::PerCpu<sync::hooks::AtomicBoolCell> = crate::percpu::PerCpu::new(
    sync::hooks::AtomicBoolCell::new(false), sync::hooks::AtomicBoolCell::new(false),
    sync::hooks::AtomicBoolCell::new(false), sync::hooks::AtomicBoolCell::new(false),
    sync::hooks::AtomicBoolCell::new(false), sync::hooks::AtomicBoolCell::new(false),
    sync::hooks::AtomicBoolCell::new(false), sync::hooks::AtomicBoolCell::new(false),
);

#[inline(always)]
pub fn on_lock_event(contended: bool, class_id: u32, wait_ns: u64) {
    let idx = if contended { 50 } else { 49 };
    if !fast_ev_active(idx) { return; }
    let guard = IN_LOCK_TRACE.this();
    if guard.swap(true) {
        return;
    }
    let mut f = String::from("class_id=");
    push_dec_u64(&mut f, class_id as u64);
    if contended {
        f.push_str(" wait_ns=");
        push_dec_u64(&mut f, wait_ns);
        emit_trace_event_nowake("lock", "lock_contended", f.as_str());
    } else {
        emit_trace_event_nowake("lock", "lock_acquire", f.as_str());
    }
    guard.store(false);
}

#[inline(always)]
pub fn on_ipc_causal(is_send: bool, kind: &str, corr_id: u64, peer_pid: u32, bytes: u64) {
    let idx = if is_send { 51 } else { 52 };
    if !fast_ev_active(idx) { return; }
    let mut f = String::from("kind=");
    f.push_str(kind);
    f.push_str(" corr_id=");
    push_dec_u64(&mut f, corr_id);
    f.push_str(" peer_pid=");
    push_dec_u64(&mut f, peer_pid as u64);
    f.push_str(" bytes=");
    push_dec_u64(&mut f, bytes);
    emit_trace_event("ipc", if is_send { "ipc_causal_send" } else { "ipc_causal_recv" }, f.as_str());
}

#[inline(always)]
pub fn on_binder_transaction(debug_id: u32, target_pid: i32) {
    if !fast_ev_active(53) { return; }
    let mut f = String::from("transaction=");
    push_dec_u64(&mut f, debug_id as u64);
    f.push_str(" dest_proc=");
    if target_pid < 0 {
        f.push('-');
        let neg: i64 = -(target_pid as i64);
        push_dec_u64(&mut f, neg as u64);
    } else {
        push_dec_u64(&mut f, target_pid as u64);
    }
    emit_trace_event("binder", "binder_transaction", f.as_str());
}

struct TraceIrqHook;
exec static TRACE_IRQ_HOOK: TraceIrqHook = TraceIrqHook;

impl crate::gic::IrqTraceHook for TraceIrqHook {
    fn on_irq_entry(&self, irq: u32) {
        on_irq_entry(irq);
    }
    fn on_irq_exit(&self, irq: u32, handled: bool) {
        on_irq_exit(irq, handled);
    }
}

pub fn register_irq_hook() {
    crate::gic::set_irq_trace_hook(&TRACE_IRQ_HOOK);
}

#[inline(always)]
pub fn sample_stack() {
    if TRACE_HOT.stack_tracer.load_relaxed() == 0 { return; }
    let t = match crate::sched::try_current() {
        Some(v) => v,
        None => return,
    };
    let stack_base = t.stack_base();
    if stack_base == 0 { return; }
    let stack_size = crate::sched::STACK_SIZE as u64;
    let stack_top = stack_base.wrapping_add(stack_size);
    let sp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSp, 0);
    let fp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFp, 0);
    let pc = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCurrentPc, 0);
    let depth = match stack_depth_from_sp(sp, stack_base, stack_size) {
        Some(v) => v,
        None => return,
    };
    if depth <= STACK_MAX_ATOMIC.load() { return; }
    let mut frames = [StackFrameRec { depth: 0, size: 0, lr: 0 }; MAX_STACK_FRAMES];
    let mut n: usize = 0;
    let mut cur_fp = fp;
    let mut prev_sp = sp;
    while n < MAX_STACK_FRAMES && fp_frame_in_bounds(cur_fp, sp, stack_top)
        invariant n <= MAX_STACK_FRAMES,
        decreases MAX_STACK_FRAMES - n,
    {
        let (next_fp, lr) = crate::module::arch_exec_op(
            crate::module::ArchExecOp::TraceReadFpPair,
            cur_fp,
            0,
            0,
            &mut [],
            &[],
        );
        frames[n] = StackFrameRec { depth: stack_top - cur_fp, size: cur_fp.saturating_sub(prev_sp), lr };
        n += 1;
        prev_sp = cur_fp;
        if !fp_step_valid(next_fp, cur_fp, stack_top) { break; }
        cur_fp = next_fp;
    }
    if n == 0 {
        frames[0] = StackFrameRec { depth, size: depth, lr: pc };
        n = 1;
    }
    if let Some(mut st_g) = STACK_STATE.try_lock_irqsave() {
        let st = &mut *st_g;
        if st.count <= MAX_STACK_FRAMES && st.record_if_deeper(depth, n, frames) {
            STACK_MAX_ATOMIC.store(depth);
        }
    }
}

// ---- Unified tracefs & debugfs VFS implementation --------------------------------------

pub struct TraceFs { sb_id: usize, is_debugfs: bool }
pub fn new_tracefs() -> (res: vfs::FsHandle) { vfs::FsHandle::new(Arc::new(TraceFs { sb_id: vfs::alloc_sb_id(), is_debugfs: false })) }
pub fn new_debugfs() -> (res: vfs::FsHandle) { vfs::FsHandle::new(Arc::new(TraceFs { sb_id: vfs::alloc_sb_id(), is_debugfs: true })) }

exec static ROOT_FILES: [(&str, u16, bool); 27] = [
    ("available_tracers", 0, true), ("current_tracer", 1, false), ("tracing_on", 2, false),
    ("tracing_enabled", 3, false), ("tracing_cpumask", 4, false), ("trace", 5, false),
    ("trace_pipe", 6, true), ("trace_clock", 7, false), ("trace_marker", 8, false),
    ("trace_options", 9, false), ("buffer_size_kb", 10, false), ("buffer_total_size_kb", 11, true),
    ("set_ftrace_filter", 12, false), ("set_ftrace_notrace", 13, false), ("set_ftrace_pid", 14, false),
    ("set_event", 15, false), ("set_event_pid", 16, false), ("available_filter_functions", 17, true),
    ("available_events", 18, true), ("dynamic_events", 19, false), ("kprobe_events", 20, false),
    ("kprobe_profile", 21, true), ("uprobe_events", 22, false), ("uprobe_profile", 23, true),
    ("stack_max_size", 24, false), ("stack_trace", 25, true), ("max_graph_depth", 26, false),
];
exec static EXTRA_ROOT_FILES: [(&str, u16, bool); 3] = [
    ("tracing_max_latency", 27, false), ("function_profile_enabled", 28, false), ("README", 29, true),
];

exec static TFS_HAS_ATTRS: AtomicBoolCell = AtomicBoolCell::new(false);
exec static TFS_ATTRS_CLASS: LockClass = LockClass::new("trace_attrs");
exec static TFS_ATTRS: SpinLock<Option<BTreeMap<Ino, (u32, u32, u32)>>> =
    SpinLock::new(&TFS_ATTRS_CLASS, None);

fn tfs_apply_attr(mut a: Attr) -> (res: Attr) {
    if !TFS_HAS_ATTRS.load_relaxed() {
        return a;
    }
    let g = TFS_ATTRS.lock_irqsave();
    if let Some(ref map) = *g {
        if let Some(&(uid, gid, perm)) = map.get(&a.ino) {
            a.uid = uid;
            a.gid = gid;
            a.mode = (a.mode & 0o170000u32) | (perm & 0o7777u32);
        }
    }
    a
}

fn tfs_attr(ino: Ino, is_dir: bool, ro: bool) -> (res: Attr) {
    Attr {
        ino,
        mode: if is_dir { S_IFDIR | 0o700 } else { S_IFREG | if ro { 0o400 } else { 0o600 } },
        nlink: if is_dir { 2 } else { 1 },
        uid: 0,
        gid: 0,
        rdev: 0,
        size: 0,
        blocks: 0,
        blksize: 4096,
        atime: 0,
        mtime: 0,
        ctime: 0,
    }
}

fn root_file_id_by_name(name: &str) -> (res: Option<u16>) {
    let rf = &ROOT_FILES;
    let rn = rf.len();
    let mut i: usize = 0;
    while i < rn
        invariant
            i <= rn,
            rn == rf@.len(),
        decreases rn - i,
    {
        if str_eq(rf[i].0, name) {
            return Some(rf[i].1);
        }
        i += 1;
    }
    let ef = &EXTRA_ROOT_FILES;
    let en = ef.len();
    i = 0;
    while i < en
        invariant
            i <= en,
            en == ef@.len(),
        decreases en - i,
    {
        if str_eq(ef[i].0, name) {
            return Some(ef[i].1);
        }
        i += 1;
    }
    None
}

fn root_file_ro_by_id(id: u16) -> (res: Option<bool>) {
    let rf = &ROOT_FILES;
    let rn = rf.len();
    let mut i: usize = 0;
    while i < rn
        invariant
            i <= rn,
            rn == rf@.len(),
        decreases rn - i,
    {
        if rf[i].1 == id {
            return Some(rf[i].2);
        }
        i += 1;
    }
    let ef = &EXTRA_ROOT_FILES;
    let en = ef.len();
    i = 0;
    while i < en
        invariant
            i <= en,
            en == ef@.len(),
        decreases en - i,
    {
        if ef[i].1 == id {
            return Some(ef[i].2);
        }
        i += 1;
    }
    None
}

fn sift_down_seq_idx(a: &mut Vec<(u64, usize)>, start: usize, end: usize)
    requires
        start < end,
        end <= old(a)@.len(),
    ensures
        final(a)@.len() == old(a)@.len(),
{
    let mut root = start;
    while root < end
        invariant
            start <= root < end,
            end <= a@.len(),
            a@.len() == old(a)@.len(),
        decreases end - root,
    {
        if root >= end - 1 - root {
            break;
        }
        let left = root * 2 + 1;
        let mut swap_idx = root;
        if a[swap_idx].0 < a[left].0 {
            swap_idx = left;
        }
        if left + 1 < end && a[swap_idx].0 < a[left + 1].0 {
            swap_idx = left + 1;
        }
        if swap_idx == root {
            break;
        }
        let tk = a[root].0;
        let tv = a[root].1;
        let sk = a[swap_idx].0;
        let sv = a[swap_idx].1;
        a[root].0 = sk;
        a[root].1 = sv;
        a[swap_idx].0 = tk;
        a[swap_idx].1 = tv;
        root = swap_idx;
    }
}

fn heapsort_seq_idx(a: &mut Vec<(u64, usize)>)
    ensures
        final(a)@.len() == old(a)@.len(),
{
    let n = a.len();
    if n <= 1 {
        return;
    }
    let mut start = n / 2;
    while start > 0
        invariant
            start <= n / 2,
            n == a@.len(),
            a@.len() == old(a)@.len(),
        decreases start,
    {
        start -= 1;
        sift_down_seq_idx(a, start, n);
    }
    let mut end = n;
    while end > 1
        invariant
            1 <= end <= n,
            n == a@.len(),
            a@.len() == old(a)@.len(),
        decreases end,
    {
        end -= 1;
        let tk = a[0].0;
        let tv = a[0].1;
        let ek = a[end].0;
        let ev = a[end].1;
        a[0].0 = ek;
        a[0].1 = ev;
        a[end].0 = tk;
        a[end].1 = tv;
        sift_down_seq_idx(a, 0, end);
    }
}

fn push_str_left_pad(out: &mut String, s: &str, width: usize) {
    out.push_str(s);
    let len = s.as_bytes().len();
    if len < width {
        let mut pad = len;
        while pad < width
            invariant pad <= width,
            decreases width - pad,
        {
            out.push(' ');
            pad += 1;
        }
    }
}

fn fmt_u64_nl_bytes(v: u64) -> (res: Vec<u8>) {
    let mut s = String::new();
    push_dec_u64(&mut s, v);
    s.push('\n');
    vec_from_slice(s.as_str().as_bytes())
}

fn snapshot_bytes(inst: u8, cpu_filter: Option<usize>) -> (res: Vec<u8>) {
    let mut rows: Vec<String> = Vec::new();
    let mut order: Vec<(u64, usize)> = Vec::new();
    let online = popcount_u64(crate::smp::online_mask());
    let mut total_written: u64 = 0;
    let tracer = match inst_get_tracer_mode(inst) {
        TRACER_FUNCTION => "function",
        TRACER_GRAPH => "function_graph",
        _ => "nop",
    };
    let mut cpus: Vec<usize> = Vec::new();
    match cpu_filter {
        Some(c) if c < MAX_CPUS => cpus.push(c),
        _ => {
            let mut c: usize = 0;
            while c < MAX_CPUS
                invariant c <= MAX_CPUS,
                decreases MAX_CPUS - c,
            {
                cpus.push(c);
                c += 1;
            }
        }
    }
    if inst == 0 {
        let mut ci: usize = 0;
        while ci < cpus.len()
            invariant ci <= cpus@.len(),
            decreases cpus@.len() - ci,
        {
            let c = cpus[ci];
            if c < MAX_CPUS {
                let r_g = ROOT_CPU_RINGS[c].lock_irqsave();
                let r = &*r_g;
                let head = r.cur.head;
                total_written = total_written.saturating_add(head);
                let mut seq = r.cur.oldest_seq();
                while seq < head
                    invariant seq <= head,
                    decreases head - seq,
                {
                    let si = RingCursor::seq_slot_idx(seq);
                    if si < RING_CAP {
                        let slen = clamp_slot_len(r.slots[si].len, ENTRY_CAP);
                        if slen <= ENTRY_CAP {
                            if let Ok(line) = bytes_slice_to_utf8_string(&r.slots[si].buf[..slen]) {
                                order.push((r.seqs[si], rows.len()));
                                rows.push(line);
                            }
                        }
                    }
                    seq += 1;
                }
            }
            ci += 1;
        }
    } else {
        let idx = (inst - 1) as usize;
        let insts = INSTANCES.lock_irqsave();
        let r_insts: &Vec<Option<Box<TraceInstance>>> = &*insts;
        if idx < r_insts.len() {
            if let Some(ref ti) = r_insts[idx] {
                let mut ci: usize = 0;
                while ci < cpus.len()
                    invariant ci <= cpus@.len(),
                    decreases cpus@.len() - ci,
                {
                    let c = cpus[ci];
                    if c < ti.rings.len() {
                        let r_g = ti.rings[c].lock_irqsave();
                        let r = &*r_g;
                        let head = r.cur.head;
                        total_written = total_written.saturating_add(head);
                        let mut seq = r.cur.oldest_seq();
                        while seq < head
                            invariant seq <= head,
                            decreases head - seq,
                        {
                            let si = RingCursor::seq_slot_idx(seq);
                            if si < RING_CAP {
                                let slen = clamp_slot_len(r.slots[si].len, ENTRY_CAP);
                                if slen <= ENTRY_CAP {
                                    if let Ok(line) = bytes_slice_to_utf8_string(&r.slots[si].buf[..slen]) {
                                        order.push((r.seqs[si], rows.len()));
                                        rows.push(line);
                                    }
                                }
                            }
                            seq += 1;
                        }
                    }
                    ci += 1;
                }
            }
        }
    }
    heapsort_seq_idx(&mut order);
    let mut s = String::from("# tracer: ");
    s.push_str(tracer);
    s.push_str("\n#\n# entries-in-buffer/entries-written: ");
    push_dec_u64(&mut s, rows.len() as u64);
    s.push('/');
    push_dec_u64(&mut s, total_written);
    s.push_str("   #P:");
    push_dec_u64(&mut s, online as u64);
    s.push_str("\n#\n#           TASK-PID     CPU#  |||||  TIMESTAMP  FUNCTION\n#              | |         |   |||||     |         |\n");
    let mut ri: usize = 0;
    while ri < order.len()
        invariant ri <= order@.len(),
        decreases order@.len() - ri,
    {
        let idx = order[ri].1;
        if idx < rows.len() {
            s.push_str(rows[idx].as_str());
        }
        ri += 1;
    }
    vec_from_slice(s.as_str().as_bytes())
}

fn pipe_read_once(inst: u8, cpus: &Vec<usize>, buf: &mut [u8]) -> (written: usize) {
    let mut written: usize = 0;
    if inst == 0 {
        while written < buf.len()
            invariant written <= buf@.len(),
            decreases buf@.len() - written,
        {
            let mut best: Option<(u64, usize)> = None;
            let mut ci: usize = 0;
            while ci < cpus.len()
                invariant ci <= cpus@.len(),
                decreases cpus@.len() - ci,
            {
                let c = cpus[ci];
                if c < MAX_CPUS {
                    let mut r = ROOT_CPU_RINGS[c].lock_irqsave();
                    let r_mut: &mut TraceRing = &mut *r;
                    r_mut.cur.clamp_pipe_cursor();
                    if r_mut.cur.pipe_read < r_mut.cur.head {
                        let sidx = RingCursor::seq_slot_idx(r_mut.cur.pipe_read);
                        if sidx < RING_CAP {
                            let seq = r_mut.seqs[sidx];
                            let take = match best {
                                Some((bs, _)) => seq < bs,
                                None => true,
                            };
                            if take {
                                best = Some((seq, c));
                            }
                        }
                    }
                }
                ci += 1;
            }
            let bc = match best {
                Some((_, c)) => c,
                None => break,
            };
            if bc >= MAX_CPUS {
                break;
            }
            let mut r = ROOT_CPU_RINGS[bc].lock_irqsave();
            let r_mut: &mut TraceRing = &mut *r;
            r_mut.cur.clamp_pipe_cursor();
            let idx = match r_mut.cur.advance_pipe() {
                Some(v) => v,
                None => break,
            };
            if idx >= RING_CAP {
                break;
            }
            let n = clamp_slot_len(r_mut.slots[idx].len, buf.len() - written);
            if n == 0 || n > ENTRY_CAP || written + n > buf.len() {
                break;
            }
            slice_copy(&mut buf[written..written + n], &r_mut.slots[idx].buf[..n]);
            written += n;
        }
        return written;
    }
    let idx_i = (inst - 1) as usize;
    let insts = INSTANCES.lock_irqsave();
    let r_insts: &Vec<Option<Box<TraceInstance>>> = &*insts;
    if idx_i < r_insts.len() {
        if let Some(ref ti) = r_insts[idx_i] {
            while written < buf.len()
                invariant written <= buf@.len(),
                decreases buf@.len() - written,
            {
                let mut best: Option<(u64, usize)> = None;
                let mut ci: usize = 0;
                while ci < cpus.len()
                    invariant ci <= cpus@.len(),
                    decreases cpus@.len() - ci,
                {
                    let c = cpus[ci];
                    if c < ti.rings.len() {
                        let mut r = ti.rings[c].lock_irqsave();
                        let r_mut: &mut TraceRing = &mut *r;
                        r_mut.cur.clamp_pipe_cursor();
                        if r_mut.cur.pipe_read < r_mut.cur.head {
                            let sidx = RingCursor::seq_slot_idx(r_mut.cur.pipe_read);
                            if sidx < RING_CAP {
                                let seq = r_mut.seqs[sidx];
                                let take = match best {
                                    Some((bs, _)) => seq < bs,
                                    None => true,
                                };
                                if take {
                                    best = Some((seq, c));
                                }
                            }
                        }
                    }
                    ci += 1;
                }
                let bc = match best {
                    Some((_, c)) => c,
                    None => break,
                };
                if bc >= ti.rings.len() {
                    break;
                }
                let mut r = ti.rings[bc].lock_irqsave();
                let r_mut: &mut TraceRing = &mut *r;
                r_mut.cur.clamp_pipe_cursor();
                let idx = match r_mut.cur.advance_pipe() {
                    Some(v) => v,
                    None => break,
                };
                if idx >= RING_CAP {
                    break;
                }
                let n = clamp_slot_len(r_mut.slots[idx].len, buf.len() - written);
                if n == 0 || n > ENTRY_CAP || written + n > buf.len() {
                    break;
                }
                slice_copy(&mut buf[written..written + n], &r_mut.slots[idx].buf[..n]);
                written += n;
            }
        }
    }
    written
}

#[verifier::exec_allows_no_decreases_clause]
fn trace_pipe_read_blocking(inst: u8, cpus: &Vec<usize>, buf: &mut [u8]) -> (res: vfs::Result<usize>) {
    loop {
        let written = pipe_read_once(inst, cpus, buf);
        if written > 0 {
            return Ok(written);
        }
        if crate::signal::pending_for_current() {
            return Err(EINTR);
        }
        let deadline = crate::time::now_ns().saturating_add(10_000_000);
        PIPE_WQ.wait_until_deadline(|| false, Some(deadline), true);
    }
}

fn replace_slash_with_underscore(s: &str) -> (res: String) {
    let b = s.as_bytes();
    let mut out = String::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(),
        decreases b@.len() - i,
    {
        let ch = if b[i] == b'/' { '_' } else { b[i] as char };
        out.push(ch);
        i += 1;
    }
    out
}

fn rsplit_last_slash(b: &[u8]) -> (out: &[u8]) {
    let mut i = b.len();
    while i > 0
        invariant i <= b@.len(),
        decreases i,
    {
        i -= 1;
        if b[i] == b'/' {
            return &b[i + 1..];
        }
    }
    b
}

enum ProbeOp {
    Add(Probe),
    Del(String),
}

fn is_root_instances_dir(dir: Ino) -> (ok: bool) {
    match unpack_tfs_ino(dir) {
        Some((0, kind, 0, 0)) => kind == KIND_INSTANCES,
        _ => false,
    }
}

impl FileSystem for TraceFs {
    fn name(&self) -> (res: &'static str) { if self.is_debugfs { "debugfs" } else { "tracefs" } }
    fn sb_id(&self) -> (res: usize) { self.sb_id }
    fn root(&self) -> (res: Ino) { if self.is_debugfs { INO_DEBUG_ROOT } else { pack_tfs_ino(0, KIND_ROOT, 0, 0) } }

    fn lookup(&self, dir: Ino, name: &str) -> (res: vfs::Result<Ino>) {
        if str_eq(name, ".") { return Ok(dir); }
        if dir == INO_DEBUG_ROOT {
            if str_eq(name, "..") {
                return Ok(INO_DEBUG_ROOT);
            } else if str_eq(name, "tracing") {
                return Ok(pack_tfs_ino(0, KIND_ROOT, 0, 0));
            } else if str_eq(name, "wakeup_sources") {
                return Ok(pack_tfs_ino(0, KIND_DEBUG_WAKEUP, 0, 0));
            } else if str_eq(name, "wx_check") {
                return Ok(pack_tfs_ino(0, KIND_DEBUG_WX_CHECK, 0, 0));
            } else if str_eq(name, "clk") {
                return Ok(pack_tfs_ino(0, KIND_DEBUG_CLK_DIR, 0, 0));
            } else {
                return Err(ENOENT);
            }
        }
        if let Some((is_kp, idx, 0)) = decode_probe_ino(dir) {
            let cfg = CFG.lock_irqsave();
            let list = if is_kp { &cfg.kprobes } else { &cfg.uprobes };
            if idx >= list.len() { return Err(ENOENT); }
            if str_eq(name, "..") {
                return Ok(pack_tfs_ino(0, if is_kp { KIND_EV_KPROBES } else { KIND_EV_UPROBES }, 0, 0));
            } else if str_eq(name, "enable") {
                return match encode_probe_ino(is_kp, idx, 1) { Some(v) => Ok(v), None => Err(ENOENT) };
            } else if str_eq(name, "id") {
                return match encode_probe_ino(is_kp, idx, 2) { Some(v) => Ok(v), None => Err(ENOENT) };
            } else if str_eq(name, "format") {
                return match encode_probe_ino(is_kp, idx, 3) { Some(v) => Ok(v), None => Err(ENOENT) };
            } else if str_eq(name, "filter") {
                return Ok(pack_tfs_ino(0, KIND_PROBE_EXTRA, idx as u16, if is_kp { 0 } else { 2 }));
            } else if str_eq(name, "trigger") {
                return Ok(pack_tfs_ino(0, KIND_PROBE_EXTRA, idx as u16, if is_kp { 1 } else { 3 }));
            } else {
                return Err(ENOENT);
            }
        }
        let (inst, kind, a, _b) = match unpack_tfs_ino(dir) {
            Some(v) => v,
            None => return Err(ENOTDIR),
        };
        if !inst_exists(inst) {
            return Err(ENOENT);
        }
        if kind == KIND_ROOT {
            if str_eq(name, "..") {
                return if inst > 0 {
                    Ok(pack_tfs_ino(0, KIND_INSTANCES, 0, 0))
                } else if self.is_debugfs {
                    Ok(INO_DEBUG_ROOT)
                } else {
                    Ok(pack_tfs_ino(0, KIND_ROOT, 0, 0))
                };
            }
            if let Some(id) = root_file_id_by_name(name) {
                return Ok(pack_tfs_ino(inst, KIND_FILE, id, 0));
            }
            if str_eq(name, "events") {
                Ok(pack_tfs_ino(inst, KIND_EVENTS, 0, 0))
            } else if str_eq(name, "instances") && inst == 0 {
                Ok(pack_tfs_ino(0, KIND_INSTANCES, 0, 0))
            } else if str_eq(name, "options") {
                Ok(pack_tfs_ino(inst, KIND_OPTIONS, 0, 0))
            } else if str_eq(name, "per_cpu") {
                Ok(pack_tfs_ino(inst, KIND_PER_CPU, 0, 0))
            } else if str_eq(name, "trace_stat") {
                Ok(pack_tfs_ino(inst, KIND_TRACE_STAT, 0, 0))
            } else {
                Err(ENOENT)
            }
        } else if kind == KIND_EVENTS {
            if str_eq(name, "..") {
                Ok(pack_tfs_ino(inst, KIND_ROOT, 0, 0))
            } else if str_eq(name, "enable") {
                Ok(pack_tfs_ino(inst, KIND_EV_GLOBAL_EN, 0, 0))
            } else if str_eq(name, "header_page") {
                Ok(pack_tfs_ino(inst, KIND_EV_HEADER, 0, 0))
            } else if str_eq(name, "kprobes") && inst == 0 {
                Ok(pack_tfs_ino(0, KIND_EV_KPROBES, 0, 0))
            } else if str_eq(name, "uprobes") && inst == 0 {
                Ok(pack_tfs_ino(0, KIND_EV_UPROBES, 0, 0))
            } else {
                match find_ev_cat(name) {
                    Some(ci) => Ok(pack_tfs_ino(inst, KIND_EV_CAT, ci as u16, 0)),
                    None => Err(ENOENT),
                }
            }
        } else if kind == KIND_EV_CAT {
            if str_eq(name, "..") { return Ok(pack_tfs_ino(inst, KIND_EVENTS, 0, 0)); }
            if str_eq(name, "enable") { return Ok(pack_tfs_ino(inst, KIND_EV_CAT_EN, a, 0)); }
            if (a as usize) >= EV_CATS.len() { return Err(ENOENT); }
            let cat = EV_CATS[a as usize];
            match find_static_event(cat, name) {
                Some(ei) => Ok(pack_tfs_ino(inst, KIND_EV_DIR, ei as u16, 0)),
                None => Err(ENOENT),
            }
        } else if kind == KIND_EV_DIR {
            if str_eq(name, "..") {
                if (a as usize) >= NUM_EVENTS { return Err(ENOENT); }
                let cat = STATIC_EVENTS[a as usize].cat;
                let cidx = find_ev_cat(cat).unwrap_or(0);
                return Ok(pack_tfs_ino(inst, KIND_EV_CAT, cidx as u16, 0));
            }
            if str_eq(name, "enable") { Ok(pack_tfs_ino(inst, KIND_EV_FILE, a, 0)) }
            else if str_eq(name, "id") { Ok(pack_tfs_ino(inst, KIND_EV_FILE, a, 1)) }
            else if str_eq(name, "format") { Ok(pack_tfs_ino(inst, KIND_EV_FILE, a, 2)) }
            else if str_eq(name, "filter") { Ok(pack_tfs_ino(inst, KIND_EV_FILE, a, 3)) }
            else if str_eq(name, "trigger") { Ok(pack_tfs_ino(inst, KIND_EV_FILE, a, 4)) }
            else { Err(ENOENT) }
        } else if kind == KIND_EV_KPROBES || kind == KIND_EV_UPROBES {
            if str_eq(name, "..") { return Ok(pack_tfs_ino(0, KIND_EVENTS, 0, 0)); }
            let is_kp = kind == KIND_EV_KPROBES;
            let cfg = CFG.lock_irqsave();
            let list = if is_kp { &cfg.kprobes } else { &cfg.uprobes };
            match find_probe_by_name(list, name) {
                Some(pos) => match encode_probe_ino(is_kp, pos, 0) { Some(v) => Ok(v), None => Err(ENOENT) },
                None => Err(ENOENT),
            }
        } else if kind == KIND_INSTANCES {
            if str_eq(name, "..") { return Ok(pack_tfs_ino(0, KIND_ROOT, 0, 0)); }
            let insts = INSTANCES.lock_irqsave();
            match find_inst_by_name(&*insts, name) {
                Some(pos) => if pos < 254 { Ok(pack_tfs_ino((pos + 1) as u8, KIND_ROOT, 0, 0)) } else { Err(ENOENT) },
                None => Err(ENOENT),
            }
        } else if kind == KIND_OPTIONS {
            if str_eq(name, "..") { return Ok(pack_tfs_ino(inst, KIND_ROOT, 0, 0)); }
            match find_trace_opt(name) {
                Some(oi) => Ok(pack_tfs_ino(inst, KIND_OPT_FILE, oi as u16, 0)),
                None => Err(ENOENT),
            }
        } else if kind == KIND_PER_CPU {
            if str_eq(name, "..") { return Ok(pack_tfs_ino(inst, KIND_ROOT, 0, 0)); }
            let nb = name.as_bytes();
            if !bytes_starts_with(nb, b"cpu") || nb.len() < 3 {
                return Err(ENOENT);
            }
            let cpu = match parse_u64_dec(&nb[3..]) {
                Some(v) => v as usize,
                None => return Err(ENOENT),
            };
            if cpu >= MAX_CPUS { return Err(ENOENT); }
            Ok(pack_tfs_ino(inst, KIND_CPU_DIR, cpu as u16, 0))
        } else if kind == KIND_CPU_DIR {
            if str_eq(name, "..") { Ok(pack_tfs_ino(inst, KIND_PER_CPU, 0, 0)) }
            else if str_eq(name, "trace") { Ok(pack_tfs_ino(inst, KIND_CPU_FILE, a, 0)) }
            else if str_eq(name, "trace_pipe") { Ok(pack_tfs_ino(inst, KIND_CPU_FILE, a, 1)) }
            else if str_eq(name, "stats") { Ok(pack_tfs_ino(inst, KIND_CPU_FILE, a, 2)) }
            else if str_eq(name, "buffer_size_kb") { Ok(pack_tfs_ino(inst, KIND_CPU_FILE, a, 3)) }
            else { Err(ENOENT) }
        } else if kind == KIND_TRACE_STAT {
            if str_eq(name, "..") { return Ok(pack_tfs_ino(inst, KIND_ROOT, 0, 0)); }
            let nb = name.as_bytes();
            if !bytes_starts_with(nb, b"function") || nb.len() < 8 {
                return Err(ENOENT);
            }
            let cpu = match parse_u64_dec(&nb[8..]) {
                Some(v) => v as usize,
                None => return Err(ENOENT),
            };
            if cpu >= MAX_CPUS { return Err(ENOENT); }
            Ok(pack_tfs_ino(inst, KIND_STAT_FILE, cpu as u16, 0))
        } else if inst == 0 && kind == KIND_DEBUG_CLK_DIR {
            if str_eq(name, "..") {
                Ok(INO_DEBUG_ROOT)
            } else if str_eq(name, "clk_summary") {
                Ok(pack_tfs_ino(0, KIND_DEBUG_CLK_SUMMARY, 0, 0))
            } else {
                Err(ENOENT)
            }
        } else {
            Err(ENOTDIR)
        }
    }

    fn getattr(&self, ino: Ino) -> (res: vfs::Result<Attr>) {
        if ino == INO_DEBUG_ROOT {
            return Ok(tfs_apply_attr(tfs_attr(ino, true, true)));
        }
        if let Some((is_kp, idx, sub)) = decode_probe_ino(ino) {
            let (is_dir, ro) = {
                let cfg = CFG.lock_irqsave();
                let list = if is_kp { &cfg.kprobes } else { &cfg.uprobes };
                if idx >= list.len() || sub > 3 { return Err(ENOENT); }
                if sub == 0 {
                    (true, true)
                } else {
                    (false, sub == 2 || sub == 3)
                }
            };
            return Ok(tfs_apply_attr(tfs_attr(ino, is_dir, ro)));
        }
        let (inst, kind, a, b) = match unpack_tfs_ino(ino) {
            Some(v) => v,
            None => return Err(ENOENT),
        };
        if !inst_exists(inst) {
            return Err(ENOENT);
        }
        if kind == KIND_ROOT || kind == KIND_EVENTS || kind == KIND_EV_CAT || kind == KIND_EV_DIR
            || kind == KIND_EV_KPROBES || kind == KIND_EV_UPROBES || kind == KIND_INSTANCES
            || kind == KIND_OPTIONS || kind == KIND_PER_CPU || kind == KIND_CPU_DIR
            || kind == KIND_TRACE_STAT || kind == KIND_DEBUG_CLK_DIR
        {
            return Ok(tfs_apply_attr(tfs_attr(ino, true, true)));
        }
        let ro = if kind == KIND_FILE {
            match root_file_ro_by_id(a) {
                Some(v) => v,
                None => return Err(ENOENT),
            }
        } else if kind == KIND_EV_HEADER || kind == KIND_STAT_FILE || kind == KIND_DEBUG_WAKEUP || kind == KIND_DEBUG_CLK_SUMMARY || kind == KIND_DEBUG_WX_CHECK {
            true
        } else if kind == KIND_EV_FILE || kind == KIND_CPU_FILE {
            b == 1 || b == 2
        } else if kind == KIND_EV_GLOBAL_EN || kind == KIND_EV_CAT_EN || kind == KIND_OPT_FILE || kind == KIND_PROBE_EXTRA {
            false
        } else {
            return Err(ENOENT);
        };
        Ok(tfs_apply_attr(tfs_attr(ino, false, ro)))
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> (res: vfs::Result<usize>) {
        if let Some((is_kp, idx, sub)) = decode_probe_ino(ino) {
            let mut s = String::new();
            {
                let cfg = CFG.lock_irqsave();
                let list = if is_kp { &cfg.kprobes } else { &cfg.uprobes };
                if idx >= list.len() { return Err(ENOENT); }
                let p = &list[idx];
                let eid = match probe_event_id(is_kp, idx) {
                    Some(v) => v,
                    None => return Err(ENOENT),
                };
                if sub == 1 {
                    push_dec_u64(&mut s, if p.enabled { 1 } else { 0 });
                    s.push('\n');
                } else if sub == 2 {
                    push_dec_u64(&mut s, eid);
                    s.push('\n');
                } else if sub == 3 {
                    s.push_str("name: ");
                    s.push_str(p.name.as_str());
                    s.push_str("\nID: ");
                    push_dec_u64(&mut s, eid);
                    s.push_str("\nformat:\n\tfield:unsigned short common_type;\toffset:0;\tsize:2;\tsigned:0;\n\tfield:unsigned long __probe_ip;\toffset:8;\tsize:8;\tsigned:0;\nprint fmt: \"(%lx)\", REC->__probe_ip\n");
                } else {
                    return Err(EISDIR);
                }
            }
            let db = s.as_str().as_bytes();
            if off >= db.len() as u64 { return Ok(0); }
            let avail = db.len() - (off as usize);
            let k = if buf.len() < avail { buf.len() } else { avail };
            slice_copy(&mut buf[..k], &db[off as usize..off as usize + k]);
            return Ok(k);
        }
        let (inst, kind, a, b) = match unpack_tfs_ino(ino) {
            Some(v) => v,
            None => return Err(EISDIR),
        };
        if (kind == KIND_FILE && a == 6) || (kind == KIND_CPU_FILE && b == 1) {
            let mut cpus: Vec<usize> = Vec::new();
            if kind == KIND_CPU_FILE && (a as usize) < MAX_CPUS {
                cpus.push(a as usize);
            } else {
                let mut c: usize = 0;
                while c < MAX_CPUS
                    invariant c <= MAX_CPUS,
                    decreases MAX_CPUS - c,
                {
                    cpus.push(c);
                    c += 1;
                }
            }
            return trace_pipe_read_blocking(inst, &cpus, buf);
        }
        let data: Vec<u8> = if kind == KIND_FILE {
            if a == 0 {
                vec_from_slice(b"function_graph function nop\n")
            } else if a == 1 {
                let m = inst_get_tracer_mode(inst);
                if m == TRACER_FUNCTION {
                    vec_from_slice(b"function\n")
                } else if m == TRACER_GRAPH {
                    vec_from_slice(b"function_graph\n")
                } else {
                    vec_from_slice(b"nop\n")
                }
            } else if a == 2 || a == 3 {
                fmt_u64_nl_bytes(inst_get_tracing_on(inst) as u64)
            } else if a == 4 {
                let v = inst_get_cpumask(inst);
                let mut s = String::new();
                push_hex_u64(&mut s, v);
                s.push('\n');
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 5 {
                snapshot_bytes(inst, None)
            } else if a == 7 {
                let m = inst_get_clock_mode(inst) as usize;
                let mut s = String::new();
                let cnames = &CLOCK_NAMES;
                let n = cnames.len();
                let mut i: usize = 0;
                while i < n
                    invariant
                        i <= n,
                        n == cnames@.len(),
                    decreases n - i,
                {
                    if i > 0 { s.push(' '); }
                    if i == m {
                        s.push('[');
                        s.push_str(cnames[i]);
                        s.push(']');
                    } else {
                        s.push_str(cnames[i]);
                    }
                    i += 1;
                }
                s.push('\n');
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 8 {
                return Err(EPERM);
            } else if a == 9 {
                let bits = inst_get_options_bits(inst);
                let mut s = String::new();
                let onames = &TRACE_OPT_NAMES;
                let n = onames.len();
                let mut i: usize = 0;
                while i < n
                    invariant
                        i <= n,
                        n == onames@.len(),
                    decreases n - i,
                {
                    if (bits & (1u32 << (i as u32))) == 0 {
                        s.push_str("no");
                    }
                    s.push_str(onames[i]);
                    s.push('\n');
                    i += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 10 || a == 11 {
                let kb = inst_get_buffer_kb(inst);
                let val = if a == 11 {
                    let ones = popcount_u64(crate::smp::online_mask());
                    let mult = if ones > 1 { ones } else { 1 };
                    kb.saturating_mul(mult)
                } else {
                    kb
                };
                fmt_u64_nl_bytes(val as u64)
            } else if a == 12 || a == 13 {
                let cfg = CFG.lock_irqsave();
                let list = if a == 12 { &cfg.filter_names } else { &cfg.notrace_names };
                let mut s = String::new();
                let mut i: usize = 0;
                while i < list.len()
                    invariant i <= list@.len(),
                    decreases list@.len() - i,
                {
                    s.push_str(list[i].as_str());
                    s.push('\n');
                    i += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 14 || a == 16 {
                let cfg = CFG.lock_irqsave();
                let list = if a == 14 { &cfg.ftrace_pids } else { &cfg.event_pids };
                if list.is_empty() {
                    vec_from_slice(b"no pid\n")
                } else {
                    let mut s = String::new();
                    let mut i: usize = 0;
                    while i < list.len()
                        invariant i <= list@.len(),
                        decreases list@.len() - i,
                    {
                        push_dec_u64(&mut s, list[i] as u64);
                        s.push('\n');
                        i += 1;
                    }
                    vec_from_slice(s.as_str().as_bytes())
                }
            } else if a == 15 {
                let mut s = String::new();
                let mut idx: usize = 0;
                while idx < NUM_EVENTS
                    invariant idx <= NUM_EVENTS,
                    decreases NUM_EVENTS - idx,
                {
                    if inst_get_ev_en(inst, idx) != 0 {
                        s.push_str(STATIC_EVENTS[idx].cat);
                        s.push(':');
                        s.push_str(STATIC_EVENTS[idx].name);
                        s.push('\n');
                    }
                    idx += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 17 {
                let mut s = String::new();
                let mut i: usize = 0;
                while i < NUM_TRACEABLE
                    invariant i <= NUM_TRACEABLE,
                    decreases NUM_TRACEABLE - i,
                {
                    s.push_str(TRACEABLE_FUNCS[i]);
                    s.push('\n');
                    i += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 18 {
                let mut s = String::new();
                let mut idx: usize = 0;
                while idx < NUM_EVENTS
                    invariant idx <= NUM_EVENTS,
                    decreases NUM_EVENTS - idx,
                {
                    s.push_str(STATIC_EVENTS[idx].cat);
                    s.push(':');
                    s.push_str(STATIC_EVENTS[idx].name);
                    s.push('\n');
                    idx += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 19 || a == 20 || a == 22 {
                let cfg_g = CFG.lock_irqsave();
                let cfg = &*cfg_g;
                let mut s = String::new();
                if a == 19 || a == 20 {
                    let nk = cfg.kprobes.len();
                    let mut i: usize = 0;
                    while i < nk
                        invariant
                            i <= nk,
                            nk == cfg.kprobes@.len(),
                        decreases nk - i,
                    {
                        let p = &cfg.kprobes[i];
                        s.push(if p.is_ret { 'r' } else { 'p' });
                        s.push_str(":kprobes/");
                        s.push_str(p.name.as_str());
                        s.push(' ');
                        s.push_str(p.target.as_str());
                        s.push('\n');
                        i += 1;
                    }
                }
                if a == 19 || a == 22 {
                    let nu = cfg.uprobes.len();
                    let mut i: usize = 0;
                    while i < nu
                        invariant
                            i <= nu,
                            nu == cfg.uprobes@.len(),
                        decreases nu - i,
                    {
                        let p = &cfg.uprobes[i];
                        s.push(if p.is_ret { 'r' } else { 'p' });
                        s.push_str(":uprobes/");
                        s.push_str(p.name.as_str());
                        s.push(' ');
                        s.push_str(p.target.as_str());
                        s.push('\n');
                        i += 1;
                    }
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 21 || a == 23 {
                let cfg = CFG.lock_irqsave();
                let list = if a == 21 { &cfg.kprobes } else { &cfg.uprobes };
                let mut s = String::new();
                let mut i: usize = 0;
                while i < list.len()
                    invariant i <= list@.len(),
                    decreases list@.len() - i,
                {
                    let p = &list[i];
                    s.push_str("  ");
                    push_str_left_pad(&mut s, p.name.as_str(), 32);
                    s.push(' ');
                    push_dec_u64_padded(&mut s, p.hits, 10, ' ');
                    s.push(' ');
                    push_dec_u64_padded(&mut s, 0, 10, ' ');
                    s.push('\n');
                    i += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 24 {
                fmt_u64_nl_bytes(STACK_MAX_ATOMIC.load())
            } else if a == 25 {
                let st_g = STACK_STATE.lock_irqsave();
                let st = &*st_g;
                let cnt = st.count;
                let mut s = String::from("#        Depth    Size   Location    (");
                push_dec_u64(&mut s, cnt as u64);
                s.push_str(" entries)\n#        -----    ----   --------\n");
                let mut i: usize = 0;
                while i < cnt && i < MAX_STACK_FRAMES
                    invariant i <= cnt,
                    decreases cnt - i,
                {
                    let f = &st.frames[i];
                    push_dec_u64_padded(&mut s, i as u64, 3, ' ');
                    s.push_str(") ");
                    push_dec_u64_padded(&mut s, f.depth, 8, ' ');
                    s.push(' ');
                    push_dec_u64_padded(&mut s, f.size, 7, ' ');
                    s.push_str("   0x");
                    push_hex_u64_padded(&mut s, f.lr, 16, false);
                    s.push('\n');
                    i += 1;
                }
                vec_from_slice(s.as_str().as_bytes())
            } else if a == 26 {
                fmt_u64_nl_bytes(inst_get_max_graph_depth(inst) as u64)
            } else if a == 27 {
                fmt_u64_nl_bytes(inst_get_max_latency(inst))
            } else if a == 28 {
                fmt_u64_nl_bytes(FUNC_PROFILE_EN.load() as u64)
            } else if a == 29 {
                vec_from_slice(b"tracing mini-HOWTO: available_tracers current_tracer tracing_on trace trace_pipe events/ instances/\n")
            } else {
                return Err(ENOENT);
            }
        } else if kind == KIND_EV_GLOBAL_EN {
            fmt_u64_nl_bytes(if inst_any_ev_en(inst) { 1 } else { 0 })
        } else if kind == KIND_EV_HEADER {
            vec_from_slice(b"\tfield: u64 timestamp;\toffset:0;\tsize:8;\tsigned:0;\n\tfield: local_t commit;\toffset:8;\tsize:8;\tsigned:1;\n\tfield: int overwrite;\toffset:16;\tsize:1;\tsigned:1;\n\tfield: char data;\toffset:16;\tsize:4080;\tsigned:1;\n")
        } else if kind == KIND_EV_CAT_EN {
            if (a as usize) >= EV_CATS.len() { return Err(ENOENT); }
            let cat = EV_CATS[a as usize];
            fmt_u64_nl_bytes(if inst_cat_ev_en(inst, cat) { 1 } else { 0 })
        } else if kind == KIND_EV_FILE {
            let ei = a as usize;
            if ei >= NUM_EVENTS { return Err(ENOENT); }
            let ev = &STATIC_EVENTS[ei];
            if b == 0 {
                fmt_u64_nl_bytes(inst_get_ev_en(inst, ei) as u64)
            } else if b == 1 {
                fmt_u64_nl_bytes(ev.id)
            } else if b == 2 {
                let mut s = String::from("name: ");
                s.push_str(ev.name);
                s.push_str("\nID: ");
                push_dec_u64(&mut s, ev.id);
                s.push_str("\nformat:\n\tfield:unsigned short common_type;\toffset:0;\tsize:2;\tsigned:0;\n\tfield:unsigned char common_flags;\toffset:2;\tsize:1;\tsigned:0;\n\tfield:unsigned char common_preempt_count;\toffset:3;\tsize:1;\tsigned:0;\n\tfield:int common_pid;\toffset:4;\tsize:4;\tsigned:1;\n\n");
                let mut fi: usize = 0;
                while fi < ev.fields.len()
                    invariant fi <= ev.fields@.len(),
                    decreases ev.fields@.len() - fi,
                {
                    let f = &ev.fields[fi];
                    s.push_str("\tfield:");
                    s.push_str(f.ty);
                    s.push(' ');
                    s.push_str(f.name);
                    s.push_str(";\toffset:");
                    push_dec_u64(&mut s, f.off as u64);
                    s.push_str(";\tsize:");
                    push_dec_u64(&mut s, f.size as u64);
                    s.push_str(";\tsigned:");
                    push_dec_u64(&mut s, f.signed as u64);
                    s.push_str(";\n");
                    fi += 1;
                }
                s.push_str("\nprint fmt: ");
                s.push_str(ev.fmt_str);
                s.push('\n');
                vec_from_slice(s.as_str().as_bytes())
            } else if b == 3 {
                let cfg_g = CFG.lock_irqsave();
                let cfg = &*cfg_g;
                if ei >= cfg.ev_filters.len() || cfg.ev_filters[ei].is_empty() {
                    vec_from_slice(b"none\n")
                } else {
                    let mut s = String::from(cfg.ev_filters[ei].as_str());
                    s.push('\n');
                    vec_from_slice(s.as_str().as_bytes())
                }
            } else if b == 4 {
                let cfg_g = CFG.lock_irqsave();
                let cfg = &*cfg_g;
                if ei >= cfg.ev_triggers.len() || cfg.ev_triggers[ei].is_empty() {
                    vec_from_slice(b"# Available triggers:\n# traceon traceoff snapshot stacktrace enable_event disable_event\n")
                } else {
                    let mut s = String::from(cfg.ev_triggers[ei].as_str());
                    s.push('\n');
                    vec_from_slice(s.as_str().as_bytes())
                }
            } else {
                return Err(ENOENT);
            }
        } else if kind == KIND_PROBE_EXTRA {
            let cfg = CFG.lock_irqsave();
            let list = if b < 2 { &cfg.kprobes } else { &cfg.uprobes };
            if (a as usize) >= list.len() { return Err(ENOENT); }
            let p = &list[a as usize];
            let txt = if (b & 1) == 1 { p.trigger.as_str() } else { p.filter.as_str() };
            if txt.is_empty() {
                vec_from_slice(b"none\n")
            } else {
                let mut s = String::from(txt);
                s.push('\n');
                vec_from_slice(s.as_str().as_bytes())
            }
        } else if kind == KIND_OPT_FILE {
            if (a as u32) >= 32 { return Err(ENOENT); }
            let bits = inst_get_options_bits(inst);
            let on = (bits & (1u32 << (a as u32))) != 0;
            fmt_u64_nl_bytes(if on { 1 } else { 0 })
        } else if kind == KIND_CPU_FILE {
            let cpu = a as usize;
            if cpu >= MAX_CPUS { return Err(ENOENT); }
            if b == 0 {
                snapshot_bytes(inst, Some(cpu))
            } else if b == 2 {
                let r = ROOT_CPU_RINGS[cpu].lock_irqsave();
                let sc = r.cur.snapshot_count();
                let mut s = String::from("entries: ");
                push_dec_u64(&mut s, sc);
                s.push_str("\noverrun: ");
                push_dec_u64(&mut s, r.overrun);
                s.push_str("\ncommit overrun: 0\nbytes: ");
                push_dec_u64(&mut s, sc.saturating_mul(ENTRY_CAP as u64));
                s.push_str("\noldest event ts: 0.0\nnow ts: ");
                push_dec_u64(&mut s, crate::time::now_ns() / 1_000_000_000);
                s.push_str(".0\ndropped events: ");
                push_dec_u64(&mut s, r.dropped);
                s.push_str("\nread events: ");
                push_dec_u64(&mut s, r.cur.pipe_read);
                s.push('\n');
                vec_from_slice(s.as_str().as_bytes())
            } else if b == 3 {
                fmt_u64_nl_bytes(BUFFER_SIZE_KB.load() as u64)
            } else {
                return Err(ENOENT);
            }
        } else if kind == KIND_STAT_FILE {
            let cpu = a as usize;
            if cpu >= MAX_CPUS { return Err(ENOENT); }
            let st_g = FUNC_STATS.lock_irqsave();
            let st = &*st_g;
            let mut s = String::from("  Function                               Hit    Time            Avg             s^2\n  --------                               ---    ----            ---             ---\n");
            let mut i: usize = 0;
            while i < NUM_TRACEABLE
                invariant
                    i <= NUM_TRACEABLE,
                    cpu < MAX_CPUS,
                decreases NUM_TRACEABLE - i,
            {
                let fs = st[cpu][i];
                if fs.hits > 0 {
                    let avg = fs.total_ns / fs.hits;
                    s.push_str("  ");
                    push_str_left_pad(&mut s, TRACEABLE_FUNCS[i], 38);
                    s.push(' ');
                    push_dec_u64_padded(&mut s, fs.hits, 6, ' ');
                    s.push_str("    ");
                    push_dec_u64(&mut s, fs.total_ns / 1000);
                    s.push('.');
                    push_dec_u64_padded(&mut s, fs.total_ns % 1000, 3, '0');
                    s.push_str(" us      ");
                    push_dec_u64(&mut s, avg / 1000);
                    s.push('.');
                    push_dec_u64_padded(&mut s, avg % 1000, 3, '0');
                    s.push_str(" us      0.0 us\n");
                }
                i += 1;
            }
            vec_from_slice(s.as_str().as_bytes())
        } else if kind == KIND_DEBUG_WAKEUP {
            vec_from_slice(crate::kexec_pm::fmt_wakeup_sources().as_str().as_bytes())
        } else if kind == KIND_DEBUG_WX_CHECK {
            let wx = crate::highmap::audit_kernel_wx(crate::bpf::sample_live_jit_va());
            let mut ws = String::new();
            ws.push_str("rwx=");
            push_dec_u64(&mut ws, wx.rwx_leaves as u64);
            ws.push_str(" head_ro_pxn=");
            push_dec_u64(&mut ws, if wx.head_ro_pxn { 1 } else { 0 });
            ws.push_str(" text_rx=");
            push_dec_u64(&mut ws, if wx.text_rx { 1 } else { 0 });
            ws.push_str(" sysroot_rx=");
            push_dec_u64(&mut ws, if wx.sysroot_rx { 1 } else { 0 });
            ws.push_str(" rodata_ro_pxn=");
            push_dec_u64(&mut ws, if wx.rodata_ro_pxn { 1 } else { 0 });
            ws.push_str(" data_rw_pxn=");
            push_dec_u64(&mut ws, if wx.data_rw_pxn { 1 } else { 0 });
            ws.push_str(" ram_rw_pxn=");
            push_dec_u64(&mut ws, if wx.ram_rw_pxn { 1 } else { 0 });
            ws.push_str(" jit_rwx=");
            push_dec_u64(&mut ws, if wx.jit_rwx { 1 } else { 0 });
            ws.push_str(" bti=");
            push_dec_u64(&mut ws, if wx.bti { 1 } else { 0 });
            ws.push('\n');
            vec_from_slice(ws.as_str().as_bytes())
        } else if kind == KIND_DEBUG_CLK_SUMMARY {
            vec_from_slice(crate::platform_devs::fmt_clk_summary().as_str().as_bytes())
        } else {
            return Err(EISDIR);
        };
        if off >= data.len() as u64 { return Ok(0); }
        let avail = data.len() - (off as usize);
        let k = if buf.len() < avail { buf.len() } else { avail };
        slice_copy(&mut buf[..k], &data.as_slice()[off as usize..off as usize + k]);
        Ok(k)
    }

    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> (res: vfs::Result<usize>) {
        if let Some((is_kp, idx, 1)) = decode_probe_ino(ino) {
            let s_owned = match bytes_slice_to_utf8_string(buf) {
                Ok(v) => v,
                Err(_) => return Err(EINVAL),
            };
            let sb = bytes_trim(s_owned.as_str().as_bytes());
            let v = match parse_u64_dec(sb) {
                Some(x) if x <= u32::MAX as u64 => x as u32,
                _ => return Err(EINVAL),
            };
            {
                let mut cfg = CFG.lock_irqsave();
                let list = if is_kp { &mut cfg.kprobes } else { &mut cfg.uprobes };
                if idx >= list.len() { return Err(ENOENT); }
                list[idx].enabled = v != 0;
            }
            trace_recompute_mask();
            return Ok(buf.len());
        }
        let (inst, kind, a, b) = match unpack_tfs_ino(ino) {
            Some(v) => v,
            None => return Err(EACCES),
        };
        let s_owned = match bytes_slice_to_utf8_string(buf) {
            Ok(v) => v,
            Err(_) => return Err(EINVAL),
        };
        let s = str_trim(s_owned.as_str());
        let sb = s.as_bytes();
        if kind == KIND_FILE {
            if a == 1 {
                let m = if str_eq(s, "nop") {
                    TRACER_NOP
                } else if str_eq(s, "function") {
                    TRACER_FUNCTION
                } else if str_eq(s, "function_graph") {
                    TRACER_GRAPH
                } else {
                    return Err(EINVAL);
                };
                if inst == 0 {
                    TRACER_MODE.store(m);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.tracer_mode.store(m); }
                    }
                }
                trace_recompute_mask();
            } else if a == 2 || a == 3 {
                let v = match parse_u64_dec(sb) {
                    Some(x) if x <= u32::MAX as u64 => x as u32,
                    _ => return Err(EINVAL),
                };
                let bval: u32 = if v != 0 { 1 } else { 0 };
                if inst == 0 {
                    TRACING_ON.store(bval);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.tracing_on.store(bval); }
                    }
                }
                trace_recompute_mask();
            } else if a == 4 {
                let m = match parse_u64_hex_bytes(sb) {
                    Some(v) => v & 0xff,
                    None => return Err(EINVAL),
                };
                let mask = if m == 0 { 1 } else { m };
                if inst == 0 {
                    TRACE_CPUMASK.store(mask);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.cpumask.store(mask); }
                    }
                }
            } else if a == 5 {
                inst_clear_rings(inst);
            } else if a == 7 {
                let cm = match decode_trace_clock_bytes(sb) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                if inst == 0 {
                    TRACE_CLOCK_MODE.store(cm);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.clock_mode.store(cm); }
                    }
                }
            } else if a == 8 {
                let enabled = inst_get_tracing_on(inst) != 0;
                if enabled {
                    let (comm, pid, cpu, ns) = trace_task_info();
                    let mut lbuf = [0u8; ENTRY_CAP];
                    let mut p = lb_push_ftrace_hdr(&mut lbuf, comm.as_bytes(), pid, cpu % MAX_CPUS, ns);
                    p = lb_push_bytes(&mut lbuf, p, b"tracing_mark_write: ");
                    p = lb_push_bytes(&mut lbuf, p, sb);
                    p = lb_push_bytes(&mut lbuf, p, b"\n");
                    let seq = TRACE_SEQ.fetch_add(1);
                    if p <= ENTRY_CAP {
                        if inst == 0 {
                            trace_emit_root_and_wake(cpu, seq, &lbuf[..p]);
                        } else {
                            let idx = (inst - 1) as usize;
                            let insts = INSTANCES.lock_irqsave();
                            let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                            if idx < r.len() {
                                if let Some(ref ti) = r[idx] {
                                    let c = cpu % MAX_CPUS;
                                    if c < ti.rings.len() {
                                        trace_push_ring(&ti.rings[c], ti.buffer_kb.load(), ti.options_bits.load(), seq, &lbuf[..p]);
                                    }
                                    PIPE_WQ.wake_all();
                                }
                            }
                        }
                    }
                }
            } else if a == 9 {
                let mut bits = inst_get_options_bits(inst);
                let mut ti: usize = 0;
                while ti < sb.len()
                    invariant ti <= sb@.len(),
                    decreases sb@.len() - ti,
                {
                    let _prev_ti = ti;
                    while ti < sb.len() && is_ascii_ws(sb[ti])
                        invariant _prev_ti <= ti <= sb@.len(),
                        decreases sb@.len() - ti,
                    {
                        ti += 1;
                    }
                    let start = ti;
                    while ti < sb.len() && !is_ascii_ws(sb[ti])
                        invariant
                            _prev_ti <= start <= ti <= sb@.len(),
                            (ti == _prev_ti ==> (ti < sb@.len() && !is_ascii_ws_spec(sb[ti as int]))),
                        decreases sb@.len() - ti,
                    {
                        ti += 1;
                    }
                    if start < ti {
                        let tok_b = &sb[start..ti];
                        if bytes_starts_with(tok_b, b"no") && tok_b.len() >= 2 {
                            let neg_s = match bytes_slice_to_utf8_string(&tok_b[2..]) {
                                Ok(v) => v,
                                Err(_) => return Err(EINVAL),
                            };
                            let idx = match find_trace_opt(neg_s.as_str()) {
                                Some(i) => i,
                                None => return Err(EINVAL),
                            };
                            bits &= !(1u32 << (idx as u32));
                        } else {
                            let tok_s = match bytes_slice_to_utf8_string(tok_b) {
                                Ok(v) => v,
                                Err(_) => return Err(EINVAL),
                            };
                            let idx = match find_trace_opt(tok_s.as_str()) {
                                Some(i) => i,
                                None => return Err(EINVAL),
                            };
                            bits |= 1u32 << (idx as u32);
                        }
                    }
                }
                if inst == 0 {
                    TRACE_OPTIONS_BITS.store(bits);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.options_bits.store(bits); }
                    }
                }
            } else if a == 10 {
                let raw_kb = match parse_u64_dec(sb) {
                    Some(x) if x <= u32::MAX as u64 => x as u32,
                    _ => return Err(EINVAL),
                };
                let c = clamp_buffer_size_kb(raw_kb);
                if inst == 0 {
                    BUFFER_SIZE_KB.store(c);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.buffer_kb.store(c); }
                    }
                }
            } else if a == 12 || a == 13 {
                if !check_traceable_count(NUM_TRACEABLE) { return Err(EINVAL); }
                let is_notrace = a == 13;
                let mut cfg = CFG.lock_irqsave();
                if s.is_empty() {
                    if off == 0 {
                        if is_notrace {
                            cfg.notrace_names.clear();
                            NOTRACE_BITS.store(0);
                        } else {
                            cfg.filter_names.clear();
                            FILTER_BITS.store(0);
                        }
                    }
                    return Ok(buf.len());
                }
                let mut mask = if off > 0 {
                    if is_notrace { NOTRACE_BITS.load() } else { FILTER_BITS.load() }
                } else {
                    0
                };
                let mut names = if off > 0 {
                    if is_notrace { clone_string_vec(&cfg.notrace_names) } else { clone_string_vec(&cfg.filter_names) }
                } else {
                    Vec::new()
                };
                let mut ti: usize = 0;
                while ti < sb.len()
                    invariant ti <= sb@.len(),
                    decreases sb@.len() - ti,
                {
                    let _prev_ti = ti;
                    while ti < sb.len() && is_ascii_ws(sb[ti])
                        invariant _prev_ti <= ti <= sb@.len(),
                        decreases sb@.len() - ti,
                    {
                        ti += 1;
                    }
                    let start = ti;
                    while ti < sb.len() && !is_ascii_ws(sb[ti])
                        invariant
                            _prev_ti <= start <= ti <= sb@.len(),
                            (ti == _prev_ti ==> (ti < sb@.len() && !is_ascii_ws_spec(sb[ti as int]))),
                        decreases sb@.len() - ti,
                    {
                        ti += 1;
                    }
                    if start < ti {
                        let tok_b = &sb[start..ti];
                        let (neg, pat_b): (bool, &[u8]) = if bytes_starts_with(tok_b, b"!") && tok_b.len() >= 1 {
                            (true, &tok_b[1..])
                        } else {
                            (false, tok_b)
                        };
                        let mut hit = false;
                        let mut idx: usize = 0;
                        while idx < NUM_TRACEABLE
                            invariant idx <= NUM_TRACEABLE,
                            decreases NUM_TRACEABLE - idx,
                        {
                            let fnm = TRACEABLE_FUNCS[idx];
                            if glob_match_bytes(pat_b, fnm.as_bytes()) {
                                hit = true;
                                if neg {
                                    mask &= !(1u64 << idx);
                                    vec_str_remove_eq(&mut names, fnm);
                                } else {
                                    mask |= 1u64 << idx;
                                    if !vec_str_contains(&names, fnm) {
                                        names.push(String::from(fnm));
                                    }
                                }
                            }
                            idx += 1;
                        }
                        if !hit && !neg { return Err(EINVAL); }
                    }
                }
                if is_notrace {
                    cfg.notrace_names = names;
                    NOTRACE_BITS.store(mask);
                } else {
                    cfg.filter_names = names;
                    FILTER_BITS.store(mask);
                }
            } else if a == 14 || a == 16 {
                let mut cfg = CFG.lock_irqsave();
                let list = if a == 16 { &mut cfg.event_pids } else { &mut cfg.ftrace_pids };
                if off == 0 { list.clear(); }
                let mut ti: usize = 0;
                while ti < sb.len()
                    invariant ti <= sb@.len(),
                    decreases sb@.len() - ti,
                {
                    let _prev_ti = ti;
                    while ti < sb.len() && is_ascii_ws(sb[ti])
                        invariant _prev_ti <= ti <= sb@.len(),
                        decreases sb@.len() - ti,
                    {
                        ti += 1;
                    }
                    let start = ti;
                    while ti < sb.len() && !is_ascii_ws(sb[ti])
                        invariant
                            _prev_ti <= start <= ti <= sb@.len(),
                            (ti == _prev_ti ==> (ti < sb@.len() && !is_ascii_ws_spec(sb[ti as int]))),
                        decreases sb@.len() - ti,
                    {
                        ti += 1;
                    }
                    if start < ti {
                        let tok_b = &sb[start..ti];
                        if bytes_eq(tok_b, b"-1") || bytes_eq(tok_b, b"no") || bytes_eq(tok_b, b"pid") {
                            list.clear();
                        } else {
                            let p = match parse_i64_dec(tok_b) {
                                Some(v) => v,
                                None => return Err(EINVAL),
                            };
                            if p < 0 {
                                list.clear();
                            } else if !vec_u32_contains(list, p as u32) {
                                list.push(p as u32);
                            }
                        }
                    }
                }
            } else if a == 15 {
                if off == 0 {
                    if inst == 0 {
                        let mut i: usize = 0;
                        while i < NUM_EVENTS
                            invariant i <= NUM_EVENTS,
                            decreases NUM_EVENTS - i,
                        {
                            EV_ENABLED[i].store(0);
                            i += 1;
                        }
                    } else {
                        let idx_i = (inst - 1) as usize;
                        let insts = INSTANCES.lock_irqsave();
                        let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                        if idx_i < r.len() {
                            if let Some(ref ti) = r[idx_i] {
                                let mut i: usize = 0;
                                while i < NUM_EVENTS
                                    invariant i <= NUM_EVENTS,
                                    decreases NUM_EVENTS - i,
                                {
                                    ti.ev_en[i].store(0);
                                    i += 1;
                                }
                            }
                        }
                    }
                }
                if !(off == 0 && s.is_empty()) {
                    let mut ti: usize = 0;
                    while ti < sb.len()
                        invariant ti <= sb@.len(),
                        decreases sb@.len() - ti,
                    {
                        let _prev_ti = ti;
                        while ti < sb.len() && is_ascii_ws(sb[ti])
                            invariant _prev_ti <= ti <= sb@.len(),
                            decreases sb@.len() - ti,
                        {
                            ti += 1;
                        }
                        let start = ti;
                        while ti < sb.len() && !is_ascii_ws(sb[ti])
                            invariant
                                _prev_ti <= start <= ti <= sb@.len(),
                                (ti == _prev_ti ==> (ti < sb@.len() && !is_ascii_ws_spec(sb[ti as int]))),
                            decreases sb@.len() - ti,
                        {
                            ti += 1;
                        }
                        if start < ti {
                            let tok_b = &sb[start..ti];
                            let (neg, pat_b): (bool, &[u8]) = if bytes_starts_with(tok_b, b"!") && tok_b.len() >= 1 {
                                (true, &tok_b[1..])
                            } else {
                                (false, tok_b)
                            };
                            let (cat_p, ev_p): (&[u8], &[u8]) = match find_bytes_sub(pat_b, b":") {
                                Some(cp) => (&pat_b[..cp], &pat_b[cp + 1..]),
                                None => (b"*", pat_b),
                            };
                            let mut matched = false;
                            let mut idx: usize = 0;
                            while idx < NUM_EVENTS
                                invariant idx <= NUM_EVENTS,
                                decreases NUM_EVENTS - idx,
                            {
                                let ev = &STATIC_EVENTS[idx];
                                if glob_match_bytes(cat_p, ev.cat.as_bytes()) && glob_match_bytes(ev_p, ev.name.as_bytes()) {
                                    matched = true;
                                    let val: u32 = if !neg { 1 } else { 0 };
                                    if inst == 0 {
                                        EV_ENABLED[idx].store(val);
                                    } else {
                                        let idx_i = (inst - 1) as usize;
                                        let insts = INSTANCES.lock_irqsave();
                                        let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                                        if idx_i < r.len() {
                                            if let Some(ref slot) = r[idx_i] {
                                                slot.ev_en[idx].store(val);
                                            }
                                        }
                                    }
                                }
                                idx += 1;
                            }
                            if !matched { return Err(ENOENT); }
                        }
                    }
                }
                trace_recompute_mask();
            } else if a == 19 || a == 20 || a == 22 {
                let is_kprobe = if a == 19 {
                    find_bytes_sub(sb, b"/").is_none()
                        || bytes_starts_with(sb, b"p:")
                        || bytes_starts_with(sb, b"r:")
                } else {
                    a == 20
                };
                let append = off > 0;
                if s.is_empty() {
                    if !append {
                        {
                            let mut cfg = CFG.lock_irqsave();
                            if is_kprobe { cfg.kprobes.clear(); } else { cfg.uprobes.clear(); }
                        }
                        trace_recompute_mask();
                    }
                    return Ok(buf.len());
                }
                let ksyms = trace_ksyms();
                let mod_syms = if is_kprobe { crate::module::kallsyms_entries() } else { Vec::new() };
                let mut text_min: u64 = 0;
                let mut ki: usize = 0;
                let mut has_min = false;
                while ki < ksyms.len()
                    invariant ki <= ksyms@.len(),
                    decreases ksyms@.len() - ki,
                {
                    if !has_min || ksyms[ki].1 < text_min {
                        text_min = ksyms[ki].1;
                        has_min = true;
                    }
                    ki += 1;
                }
                text_min = text_min & !0xfffu64;

                let mut ops: Vec<ProbeOp> = Vec::new();
                let mut only_deletes = true;
                let mut pos: usize = 0;
                while pos < sb.len()
                    invariant pos <= sb@.len(),
                    decreases sb@.len() - pos,
                {
                    let mut end = pos;
                    while end < sb.len() && sb[end] != b'\n'
                        invariant pos <= end <= sb@.len(),
                        decreases sb@.len() - end,
                    {
                        end += 1;
                    }
                    let l = bytes_trim(&sb[pos..end]);
                    pos = if end < sb.len() { end + 1 } else { sb.len() };
                    if l.is_empty() { continue; }
                    if bytes_starts_with(l, b"-") {
                        if !bytes_starts_with(l, b"-:") || l.len() < 2 { return Err(EINVAL); }
                        let after = bytes_trim(&l[2..]);
                        let mut tok_end: usize = 0;
                        while tok_end < after.len() && !is_ascii_ws(after[tok_end])
                            invariant tok_end <= after@.len(),
                            decreases after@.len() - tok_end,
                        {
                            tok_end += 1;
                        }
                        if tok_end == 0 { return Err(EINVAL); }
                        let ev_b = rsplit_last_slash(&after[..tok_end]);
                        if ev_b.is_empty() { return Err(EINVAL); }
                        let ev_s = match bytes_slice_to_utf8_string(ev_b) {
                            Ok(v) => v,
                            Err(_) => return Err(EINVAL),
                        };
                        ops.push(ProbeOp::Del(ev_s));
                        continue;
                    }
                    only_deletes = false;
                    let mut wi: usize = 0;
                    while wi < l.len() && !is_ascii_ws(l[wi])
                        invariant wi <= l@.len(),
                        decreases l@.len() - wi,
                    {
                        wi += 1;
                    }
                    let head = &l[..wi];
                    while wi < l.len() && is_ascii_ws(l[wi])
                        invariant wi <= l@.len(),
                        decreases l@.len() - wi,
                    {
                        wi += 1;
                    }
                    let t_start = wi;
                    while wi < l.len() && !is_ascii_ws(l[wi])
                        invariant t_start <= wi <= l@.len(),
                        decreases l@.len() - wi,
                    {
                        wi += 1;
                    }
                    let target_raw = &l[t_start..wi];
                    if head.is_empty() || target_raw.is_empty() { return Err(EINVAL); }
                    let is_ret = bytes_starts_with(head, b"r");
                    if !bytes_starts_with(head, b"p") && !is_ret { return Err(EINVAL); }
                    let (clean_target, addr): (String, u64) = if is_kprobe {
                        let (sym_b, off_val): (&[u8], u64) = match find_bytes_sub(target_raw, b"+") {
                            Some(p) => {
                                let ov = match parse_u64_hex_bytes(&target_raw[p + 1..]) {
                                    Some(v) => v,
                                    None => return Err(EINVAL),
                                };
                                (&target_raw[..p], ov)
                            }
                            None => (target_raw, 0u64),
                        };
                        if sym_b.is_empty() { return Err(EINVAL); }
                        let sym_s = match bytes_slice_to_utf8_string(sym_b) {
                            Ok(v) => v,
                            Err(_) => return Err(EINVAL),
                        };
                        let mut base_opt: Option<u64> = if bytes_eq(sym_b, b"_text") {
                            Some(text_min)
                        } else {
                            None
                        };
                        if base_opt.is_none() {
                            let mut j: usize = 0;
                            while j < ksyms.len()
                                invariant j <= ksyms@.len(),
                                decreases ksyms@.len() - j,
                            {
                                if str_eq(ksyms[j].0, sym_s.as_str()) {
                                    base_opt = Some(ksyms[j].1);
                                    break;
                                }
                                j += 1;
                            }
                        }
                        if base_opt.is_none() {
                            let mut j: usize = 0;
                            while j < mod_syms.len()
                                invariant j <= mod_syms@.len(),
                                decreases mod_syms@.len() - j,
                            {
                                if str_eq(mod_syms[j].1.as_str(), sym_s.as_str()) {
                                    base_opt = Some(mod_syms[j].0);
                                    break;
                                }
                                j += 1;
                            }
                        }
                        if base_opt.is_none() {
                            if let Some(ra) = parse_u64_hex_bytes(sym_b) {
                                if ra < text_min { return Err(ENOENT); }
                                base_opt = Some(ra);
                            }
                        }
                        let base_addr = match base_opt {
                            Some(a) => a,
                            None => return Err(ENOENT),
                        };
                        (sym_s, base_addr.saturating_add(off_val))
                    } else {
                        let colon = match find_bytes_sub(target_raw, b":") {
                            Some(v) => v,
                            None => return Err(EINVAL),
                        };
                        let path_b = &target_raw[..colon];
                        let off_b = &target_raw[colon + 1..];
                        if !bytes_starts_with(path_b, b"/") || path_b.len() < 2 { return Err(EINVAL); }
                        let off_u = match parse_u64_hex_bytes(off_b) {
                            Some(v) => v,
                            None => return Err(EINVAL),
                        };
                        let ts = match bytes_slice_to_utf8_string(target_raw) {
                            Ok(v) => v,
                            Err(_) => return Err(EINVAL),
                        };
                        (ts, off_u)
                    };
                    let pname = match find_bytes_sub(head, b":") {
                        Some(cp) => {
                            let ev_b = rsplit_last_slash(&head[cp + 1..]);
                            if ev_b.is_empty() { return Err(EINVAL); }
                            match bytes_slice_to_utf8_string(ev_b) {
                                Ok(v) => v,
                                Err(_) => return Err(EINVAL),
                            }
                        }
                        None => {
                            let mut nm = String::from(if is_ret { "r_" } else { "p_" });
                            let clean_rep = replace_slash_with_underscore(clean_target.as_str());
                            nm.push_str(clean_rep.as_str());
                            nm.push_str("_0");
                            nm
                        }
                    };
                    ops.push(ProbeOp::Add(Probe {
                        name: pname,
                        target: clean_target,
                        addr,
                        is_ret,
                        enabled: false,
                        hits: 0,
                        filter: String::new(),
                        trigger: String::new(),
                    }));
                }
                let () = {
                    let mut cfg = CFG.lock_irqsave();
                    let list = if is_kprobe { &mut cfg.kprobes } else { &mut cfg.uprobes };
                    if !append && !only_deletes { list.clear(); }
                    while !ops.is_empty()
                        decreases ops@.len(),
                    {
                        let op = ops.remove(0);
                        match op {
                            ProbeOp::Add(np) => {
                                if find_probe_by_name(list, np.name.as_str()).is_some() { return Err(EEXIST); }
                                if !can_add_probe(list.len()) { return Err(ENOSPC); }
                                list.push(np);
                            }
                            ProbeOp::Del(del_name) => {
                                let p_idx = match find_probe_by_name(list, del_name.as_str()) {
                                    Some(i) => i,
                                    None => return Err(ENOENT),
                                };
                                if list[p_idx].enabled { return Err(EBUSY); }
                                let _ = list.remove(p_idx);
                            }
                        }
                    }
                };
                trace_recompute_mask();
            } else if a == 24 {
                let v = match parse_u64_dec(sb) {
                    Some(x) => x,
                    None => return Err(EINVAL),
                };
                if v == 0 {
                    STACK_STATE.lock_irqsave().reset();
                    STACK_MAX_ATOMIC.store(0);
                }
            } else if a == 26 {
                let raw_d = match parse_u64_dec(sb) {
                    Some(x) if x <= u32::MAX as u64 => x as u32,
                    _ => return Err(EINVAL),
                };
                let c = clamp_max_graph_depth(raw_d);
                if inst == 0 {
                    MAX_GRAPH_DEPTH.store(c);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.max_graph_depth.store(c); }
                    }
                }
            } else if a == 27 {
                let v = match parse_u64_dec(sb) {
                    Some(x) => x,
                    None => return Err(EINVAL),
                };
                if inst == 0 {
                    TRACING_MAX_LATENCY.store(v);
                } else {
                    let idx = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx < r.len() {
                        if let Some(ref ti) = r[idx] { ti.max_latency.store(v); }
                    }
                }
            } else if a == 28 {
                let v = match parse_u64_dec(sb) {
                    Some(x) if x <= u32::MAX as u64 => x as u32,
                    _ => return Err(EINVAL),
                };
                FUNC_PROFILE_EN.store(if v != 0 { 1 } else { 0 });
                if v == 0 {
                    *FUNC_STATS.lock_irqsave() = [[FuncStat { hits: 0, total_ns: 0 }; NUM_TRACEABLE]; MAX_CPUS];
                }
                trace_recompute_mask();
            } else {
                return Err(EACCES);
            }
        } else if kind == KIND_EV_GLOBAL_EN {
            let v: u32 = if str_eq(s, "0") { 0 } else if str_eq(s, "1") { 1 } else { return Err(EINVAL); };
            if inst == 0 {
                let mut i: usize = 0;
                while i < NUM_EVENTS
                    invariant i <= NUM_EVENTS,
                    decreases NUM_EVENTS - i,
                {
                    EV_ENABLED[i].store(v);
                    i += 1;
                }
            } else {
                let idx_i = (inst - 1) as usize;
                let insts = INSTANCES.lock_irqsave();
                let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                if idx_i < r.len() {
                    if let Some(ref ti) = r[idx_i] {
                        let mut i: usize = 0;
                        while i < NUM_EVENTS
                            invariant i <= NUM_EVENTS,
                            decreases NUM_EVENTS - i,
                        {
                            ti.ev_en[i].store(v);
                            i += 1;
                        }
                    }
                }
            }
            trace_recompute_mask();
        } else if kind == KIND_EV_CAT_EN {
            let v: u32 = if str_eq(s, "0") { 0 } else if str_eq(s, "1") { 1 } else { return Err(EINVAL); };
            if (a as usize) >= EV_CATS.len() { return Err(ENOENT); }
            let cat = EV_CATS[a as usize];
            let mut i: usize = 0;
            while i < NUM_EVENTS
                invariant i <= NUM_EVENTS,
                decreases NUM_EVENTS - i,
            {
                if str_eq(STATIC_EVENTS[i].cat, cat) {
                    if inst == 0 {
                        EV_ENABLED[i].store(v);
                    } else {
                        let idx_i = (inst - 1) as usize;
                        let insts = INSTANCES.lock_irqsave();
                        let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                        if idx_i < r.len() {
                            if let Some(ref ti) = r[idx_i] { ti.ev_en[i].store(v); }
                        }
                    }
                }
                i += 1;
            }
            trace_recompute_mask();
        } else if kind == KIND_EV_FILE {
            let ei = a as usize;
            if ei >= NUM_EVENTS { return Err(ENOENT); }
            if b == 0 {
                let v = match parse_u64_dec(sb) {
                    Some(x) if x <= u32::MAX as u64 => x as u32,
                    _ => return Err(EINVAL),
                };
                let bval: u32 = if v != 0 { 1 } else { 0 };
                if inst == 0 {
                    EV_ENABLED[ei].store(bval);
                } else {
                    let idx_i = (inst - 1) as usize;
                    let insts = INSTANCES.lock_irqsave();
                    let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                    if idx_i < r.len() {
                        if let Some(ref ti) = r[idx_i] { ti.ev_en[ei].store(bval); }
                    }
                }
                trace_recompute_mask();
            } else if b == 3 {
                let mut cfg_g = CFG.lock_irqsave();
                let cfg = &mut *cfg_g;
                cfg_ensure_events(cfg);
                cfg.ev_filters[ei] = if str_eq(s, "0") || str_eq(s, "none") || s.is_empty() {
                    String::new()
                } else {
                    String::from(s)
                };
            } else if b == 4 {
                let mut cfg_g = CFG.lock_irqsave();
                let cfg = &mut *cfg_g;
                cfg_ensure_events(cfg);
                if bytes_starts_with(sb, b"!") && sb.len() >= 1 {
                    let rem_b = &sb[1..];
                    let old_s = String::from(cfg.ev_triggers[ei].as_str());
                    let ob = old_s.as_str().as_bytes();
                    let mut joined = String::new();
                    let mut p: usize = 0;
                    while p < ob.len()
                        invariant p <= ob@.len(),
                        decreases ob@.len() - p,
                    {
                        let mut end = p;
                        while end < ob.len() && ob[end] != b'\n'
                            invariant p <= end <= ob@.len(),
                            decreases ob@.len() - end,
                        {
                            end += 1;
                        }
                        let le = if end > p && ob[end - 1] == b'\r' { end - 1 } else { end };
                        let line_b = &ob[p..le];
                        if !bytes_eq(line_b, rem_b) {
                            if !joined.is_empty() { joined.push('\n'); }
                            if let Ok(ls) = bytes_slice_to_utf8_string(line_b) {
                                joined.push_str(ls.as_str());
                            }
                        }
                        if end >= ob.len() { break; }
                        p = end + 1;
                    }
                    cfg.ev_triggers[ei] = joined;
                } else if !s.is_empty() {
                    if !cfg.ev_triggers[ei].is_empty() { cfg.ev_triggers[ei].push('\n'); }
                    cfg.ev_triggers[ei].push_str(s);
                }
            } else {
                return Err(EACCES);
            }
        } else if kind == KIND_OPT_FILE {
            if (a as u32) >= 32 { return Err(EINVAL); }
            let v = match parse_u64_dec(sb) {
                Some(x) if x <= u32::MAX as u64 => x as u32,
                _ => return Err(EINVAL),
            };
            let bit = 1u32 << (a as u32);
            if inst == 0 {
                if v != 0 {
                    let _ = TRACE_OPTIONS_BITS.fetch_or(bit);
                } else {
                    let _ = TRACE_OPTIONS_BITS.fetch_and(!bit);
                }
            } else {
                let idx_i = (inst - 1) as usize;
                let insts = INSTANCES.lock_irqsave();
                let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                if idx_i < r.len() {
                    if let Some(ref ti) = r[idx_i] {
                        if v != 0 {
                            let _ = ti.options_bits.fetch_or(bit);
                        } else {
                            let _ = ti.options_bits.fetch_and(!bit);
                        }
                    }
                }
            }
        } else if kind == KIND_PROBE_EXTRA {
            let mut cfg = CFG.lock_irqsave();
            let list = if b < 2 { &mut cfg.kprobes } else { &mut cfg.uprobes };
            if (a as usize) >= list.len() { return Err(ENOENT); }
            let val = if str_eq(s, "0") || str_eq(s, "none") || s.is_empty() {
                String::new()
            } else {
                String::from(s)
            };
            if (b & 1) == 1 {
                list[a as usize].trigger = val;
            } else {
                list[a as usize].filter = val;
            }
        } else if kind == KIND_CPU_FILE && b == 0 {
            let c = if (a as usize) < MAX_CPUS { a as usize } else { MAX_CPUS - 1 };
            inst_clear_cpu_ring(inst, c);
        } else {
            return Err(EACCES);
        }
        Ok(buf.len())
    }

    fn readdir(&self, dir: Ino) -> (res: vfs::Result<Vec<DirEntry>>) {
        let mut v: Vec<DirEntry> = Vec::new();
        if dir == INO_DEBUG_ROOT {
            v.push(DirEntry { ino: INO_DEBUG_ROOT, name: String::from("."), dtype: 4 });
            v.push(DirEntry { ino: INO_DEBUG_ROOT, name: String::from(".."), dtype: 4 });
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_ROOT, 0, 0), name: String::from("tracing"), dtype: 4 });
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_DEBUG_WAKEUP, 0, 0), name: String::from("wakeup_sources"), dtype: 8 });
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_DEBUG_WX_CHECK, 0, 0), name: String::from("wx_check"), dtype: 8 });
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_DEBUG_CLK_DIR, 0, 0), name: String::from("clk"), dtype: 4 });
            return Ok(v);
        }
        if let Some((is_kp, idx, 0)) = decode_probe_ino(dir) {
            let cfg = CFG.lock_irqsave();
            let list = if is_kp { &cfg.kprobes } else { &cfg.uprobes };
            if idx >= list.len() { return Err(ENOENT); }
            let par = pack_tfs_ino(0, if is_kp { KIND_EV_KPROBES } else { KIND_EV_UPROBES }, 0, 0);
            v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
            v.push(DirEntry { ino: par, name: String::from(".."), dtype: 4 });
            if let (Some(e), Some(i), Some(f)) = (encode_probe_ino(is_kp, idx, 1), encode_probe_ino(is_kp, idx, 2), encode_probe_ino(is_kp, idx, 3)) {
                v.push(DirEntry { ino: e, name: String::from("enable"), dtype: 8 });
                v.push(DirEntry { ino: i, name: String::from("id"), dtype: 8 });
                v.push(DirEntry { ino: f, name: String::from("format"), dtype: 8 });
            }
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_PROBE_EXTRA, idx as u16, if is_kp { 0 } else { 2 }), name: String::from("filter"), dtype: 8 });
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_PROBE_EXTRA, idx as u16, if is_kp { 1 } else { 3 }), name: String::from("trigger"), dtype: 8 });
            return Ok(v);
        }
        let (inst, kind, a, _b) = match unpack_tfs_ino(dir) {
            Some(v) => v,
            None => return Err(ENOTDIR),
        };
        if inst == 0 && kind == KIND_DEBUG_CLK_DIR {
            v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
            v.push(DirEntry { ino: INO_DEBUG_ROOT, name: String::from(".."), dtype: 4 });
            v.push(DirEntry { ino: pack_tfs_ino(0, KIND_DEBUG_CLK_SUMMARY, 0, 0), name: String::from("clk_summary"), dtype: 8 });
            return Ok(v);
        }
        let dotdot = if kind == KIND_ROOT {
            if inst > 0 {
                pack_tfs_ino(0, KIND_INSTANCES, 0, 0)
            } else if self.is_debugfs {
                INO_DEBUG_ROOT
            } else {
                dir
            }
        } else if kind == KIND_EVENTS || kind == KIND_INSTANCES || kind == KIND_OPTIONS || kind == KIND_PER_CPU || kind == KIND_TRACE_STAT {
            pack_tfs_ino(inst, KIND_ROOT, 0, 0)
        } else if kind == KIND_EV_CAT || kind == KIND_EV_KPROBES || kind == KIND_EV_UPROBES {
            pack_tfs_ino(inst, KIND_EVENTS, 0, 0)
        } else if kind == KIND_EV_DIR {
            if (a as usize) >= NUM_EVENTS { return Err(ENOENT); }
            let cat = STATIC_EVENTS[a as usize].cat;
            let cidx = find_ev_cat(cat).unwrap_or(0);
            pack_tfs_ino(inst, KIND_EV_CAT, cidx as u16, 0)
        } else if kind == KIND_CPU_DIR {
            pack_tfs_ino(inst, KIND_PER_CPU, 0, 0)
        } else {
            return Err(ENOTDIR);
        };
        v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        v.push(DirEntry { ino: dotdot, name: String::from(".."), dtype: 4 });
        if kind == KIND_ROOT {
            let rf = &ROOT_FILES;
            let rn = rf.len();
            let mut i: usize = 0;
            while i < rn
                invariant
                    i <= rn,
                    rn == rf@.len(),
                decreases rn - i,
            {
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_FILE, rf[i].1, 0), name: String::from(rf[i].0), dtype: 8 });
                i += 1;
            }
            let ef = &EXTRA_ROOT_FILES;
            let en = ef.len();
            i = 0;
            while i < en
                invariant
                    i <= en,
                    en == ef@.len(),
                decreases en - i,
            {
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_FILE, ef[i].1, 0), name: String::from(ef[i].0), dtype: 8 });
                i += 1;
            }
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EVENTS, 0, 0), name: String::from("events"), dtype: 4 });
            if inst == 0 {
                v.push(DirEntry { ino: pack_tfs_ino(0, KIND_INSTANCES, 0, 0), name: String::from("instances"), dtype: 4 });
            }
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_OPTIONS, 0, 0), name: String::from("options"), dtype: 4 });
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_PER_CPU, 0, 0), name: String::from("per_cpu"), dtype: 4 });
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_TRACE_STAT, 0, 0), name: String::from("trace_stat"), dtype: 4 });
        } else if kind == KIND_EVENTS {
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EV_GLOBAL_EN, 0, 0), name: String::from("enable"), dtype: 8 });
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EV_HEADER, 0, 0), name: String::from("header_page"), dtype: 8 });
            let cats = &EV_CATS;
            let cn = cats.len();
            let mut ci: usize = 0;
            while ci < cn
                invariant
                    ci <= cn,
                    cn == cats@.len(),
                decreases cn - ci,
            {
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EV_CAT, ci as u16, 0), name: String::from(cats[ci]), dtype: 4 });
                ci += 1;
            }
            if inst == 0 {
                v.push(DirEntry { ino: pack_tfs_ino(0, KIND_EV_KPROBES, 0, 0), name: String::from("kprobes"), dtype: 4 });
                v.push(DirEntry { ino: pack_tfs_ino(0, KIND_EV_UPROBES, 0, 0), name: String::from("uprobes"), dtype: 4 });
            }
        } else if kind == KIND_EV_CAT {
            if (a as usize) >= EV_CATS.len() { return Err(ENOENT); }
            let cat = EV_CATS[a as usize];
            v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EV_CAT_EN, a, 0), name: String::from("enable"), dtype: 8 });
            let mut ei: usize = 0;
            while ei < NUM_EVENTS
                invariant ei <= NUM_EVENTS,
                decreases NUM_EVENTS - ei,
            {
                if str_eq(STATIC_EVENTS[ei].cat, cat) {
                    v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EV_DIR, ei as u16, 0), name: String::from(STATIC_EVENTS[ei].name), dtype: 4 });
                }
                ei += 1;
            }
        } else if kind == KIND_EV_DIR {
            let subs: [(u8, &str); 5] = [(0, "enable"), (1, "id"), (2, "format"), (3, "filter"), (4, "trigger")];
            let mut si: usize = 0;
            while si < 5
                invariant si <= 5,
                decreases 5 - si,
            {
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_EV_FILE, a, subs[si].0), name: String::from(subs[si].1), dtype: 8 });
                si += 1;
            }
        } else if kind == KIND_EV_KPROBES || kind == KIND_EV_UPROBES {
            let is_kp = kind == KIND_EV_KPROBES;
            let cfg = CFG.lock_irqsave();
            let list = if is_kp { &cfg.kprobes } else { &cfg.uprobes };
            let mut i: usize = 0;
            while i < list.len()
                invariant i <= list@.len(),
                decreases list@.len() - i,
            {
                if let Some(pino) = encode_probe_ino(is_kp, i, 0) {
                    v.push(DirEntry { ino: pino, name: String::from(list[i].name.as_str()), dtype: 4 });
                }
                i += 1;
            }
        } else if kind == KIND_INSTANCES {
            let insts = INSTANCES.lock_irqsave();
            let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
            let mut i: usize = 0;
            while i < r.len()
                invariant i <= r@.len(),
                decreases r@.len() - i,
            {
                if let Some(ref ti) = r[i] {
                    v.push(DirEntry { ino: pack_tfs_ino((i + 1) as u8, KIND_ROOT, 0, 0), name: String::from(ti.name.as_str()), dtype: 4 });
                }
                i += 1;
            }
        } else if kind == KIND_OPTIONS {
            let opts = &TRACE_OPT_NAMES;
            let on = opts.len();
            let mut i: usize = 0;
            while i < on
                invariant
                    i <= on,
                    on == opts@.len(),
                decreases on - i,
            {
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_OPT_FILE, i as u16, 0), name: String::from(opts[i]), dtype: 8 });
                i += 1;
            }
        } else if kind == KIND_PER_CPU {
            let ones = popcount_u64(crate::smp::online_mask()) as usize;
            let n = if ones > 1 { ones } else { 1 };
            let lim = if n < MAX_CPUS { n } else { MAX_CPUS };
            let mut c: usize = 0;
            while c < lim
                invariant c <= lim,
                decreases lim - c,
            {
                let mut nm = String::from("cpu");
                push_dec_u64(&mut nm, c as u64);
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_CPU_DIR, c as u16, 0), name: nm, dtype: 4 });
                c += 1;
            }
        } else if kind == KIND_CPU_DIR {
            let subs: [(u8, &str); 4] = [(0, "trace"), (1, "trace_pipe"), (2, "stats"), (3, "buffer_size_kb")];
            let mut si: usize = 0;
            while si < 4
                invariant si <= 4,
                decreases 4 - si,
            {
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_CPU_FILE, a, subs[si].0), name: String::from(subs[si].1), dtype: 8 });
                si += 1;
            }
        } else if kind == KIND_TRACE_STAT {
            let ones = popcount_u64(crate::smp::online_mask()) as usize;
            let n = if ones > 1 { ones } else { 1 };
            let lim = if n < MAX_CPUS { n } else { MAX_CPUS };
            let mut c: usize = 0;
            while c < lim
                invariant c <= lim,
                decreases lim - c,
            {
                let mut nm = String::from("function");
                push_dec_u64(&mut nm, c as u64);
                v.push(DirEntry { ino: pack_tfs_ino(inst, KIND_STAT_FILE, c as u16, 0), name: nm, dtype: 8 });
                c += 1;
            }
        }
        Ok(v)
    }

    fn create(&self, _: Ino, _: &str, _: u32, _: u32) -> (res: vfs::Result<Ino>) { Err(EACCES) }

    fn mkdir(&self, dir: Ino, name: &str, _: u32) -> (res: vfs::Result<Ino>) {
        if !is_root_instances_dir(dir) { return Err(EACCES); }
        if name.is_empty() || str_eq(name, ".") || str_eq(name, "..") || find_bytes_sub(name.as_bytes(), b"/").is_some() {
            return Err(EINVAL);
        }
        let slot = {
            let mut insts = INSTANCES.lock_irqsave();
            let insts_mut: &mut Vec<Option<Box<TraceInstance>>> = &mut *insts;
            if find_inst_by_name(insts_mut, name).is_some() { return Err(EEXIST); }
            let mut slot_opt: Option<usize> = None;
            let mut i: usize = 0;
            while i < insts_mut.len()
                invariant
                    i <= insts_mut@.len(),
                    slot_opt matches Some(k) ==> k < insts_mut@.len(),
                decreases insts_mut@.len() - i,
            {
                if insts_mut[i].is_none() {
                    slot_opt = Some(i);
                    break;
                }
                i += 1;
            }
            let slot = match slot_opt {
                Some(idx) => idx,
                None => {
                    if insts_mut.len() >= TRACEFS_MAX_INSTANCES {
                        return Err(ENOSPC);
                    }
                    insts_mut.push(None);
                    insts_mut.len() - 1
                }
            };
            if slot >= 254 { return Err(ENOSPC); }
            let mut rings_vec: Vec<SpinLock<TraceRing>> = Vec::new();
            let mut ci: usize = 0;
            while ci < MAX_CPUS
                invariant ci <= MAX_CPUS,
                decreases MAX_CPUS - ci,
            {
                rings_vec.push(SpinLock::new(&INST_RING_CLASS, trace_ring_init()));
                ci += 1;
            }
            let boxed = Box::new(TraceInstance {
                name: String::from(name),
                tracing_on: AtomicU32Cell::new(1),
                tracer_mode: AtomicU32Cell::new(TRACER_NOP),
                buffer_kb: AtomicU32Cell::new(1408),
                clock_mode: AtomicU32Cell::new(0),
                options_bits: AtomicU32Cell::new(0x00da_a301),
                cpumask: AtomicU64Cell::new(0xff),
                max_graph_depth: AtomicU32Cell::new(0),
                max_latency: AtomicU64Cell::new(0),
                ev_en: make_ev_en_arr(),
                rings: rings_vec,
            });
            vfs::vops::vec_set(insts_mut, slot, Some(boxed));
            slot
        };
        let _ = HAS_INSTANCES.fetch_add(1);
        trace_recompute_mask();
        Ok(pack_tfs_ino((slot + 1) as u8, KIND_ROOT, 0, 0))
    }

    fn unlink(&self, _: Ino, _: &str) -> (res: vfs::Result<()>) { Err(EACCES) }

    fn rmdir(&self, dir: Ino, name: &str) -> (res: vfs::Result<()>) {
        if !is_root_instances_dir(dir) { return Err(EACCES); }
        {
            let mut insts = INSTANCES.lock_irqsave();
            let insts_mut: &mut Vec<Option<Box<TraceInstance>>> = &mut *insts;
            let slot = match find_inst_by_name(insts_mut, name) {
                Some(v) => v,
                None => return Err(ENOENT),
            };
            vfs::vops::vec_set(insts_mut, slot, None);
        }
        let _ = HAS_INSTANCES.fetch_sub(1);
        trace_recompute_mask();
        Ok(())
    }

    fn rename(&self, _: Ino, _: &str, _: Ino, _: &str) -> (res: vfs::Result<()>) { Err(EACCES) }
    fn symlink(&self, _: Ino, _: &str, _: &str) -> (res: vfs::Result<Ino>) { Err(EACCES) }
    fn readlink(&self, _: Ino) -> (res: vfs::Result<String>) { Err(EINVAL) }
    fn link(&self, _: Ino, _: Ino, _: &str) -> (res: vfs::Result<()>) { Err(EACCES) }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> (res: vfs::Result<()>) {
        let cur = self.getattr(ino)?;
        if a.mode.is_some() || a.uid.is_some() || a.gid.is_some() {
            let uid = match a.uid { Some(u) => u, None => cur.uid };
            let gid = match a.gid { Some(g) => g, None => cur.gid };
            let perm = match a.mode { Some(m) => m & 0o7777u32, None => cur.mode & 0o7777u32 };
            {
                let mut g = TFS_ATTRS.lock_irqsave();
                if g.is_none() {
                    *g = Some(BTreeMap::new());
                }
                if let Some(ref mut map) = *g {
                    map.insert(ino, (uid, gid, perm));
                }
                TFS_HAS_ATTRS.store(true);
            }
        }
        if a.size == Some(0) {
                if let Some((inst, KIND_FILE, file_id, _)) = unpack_tfs_ino(ino) {
                    if file_id == 5 {
                        inst_clear_rings(inst);
                    } else if file_id == 12 {
                        CFG.lock_irqsave().filter_names.clear();
                        FILTER_BITS.store(0);
                    } else if file_id == 13 {
                        CFG.lock_irqsave().notrace_names.clear();
                        NOTRACE_BITS.store(0);
                    } else if file_id == 15 {
                        if inst == 0 {
                            let mut i: usize = 0;
                            while i < NUM_EVENTS
                                invariant i <= NUM_EVENTS,
                                decreases NUM_EVENTS - i,
                            {
                                EV_ENABLED[i].store(0);
                                i += 1;
                            }
                        } else {
                            let idx_i = (inst - 1) as usize;
                            let insts = INSTANCES.lock_irqsave();
                            let r: &Vec<Option<Box<TraceInstance>>> = &*insts;
                            if idx_i < r.len() {
                                if let Some(ref ti) = r[idx_i] {
                                    let mut i: usize = 0;
                                    while i < NUM_EVENTS
                                        invariant i <= NUM_EVENTS,
                                        decreases NUM_EVENTS - i,
                                    {
                                        ti.ev_en[i].store(0);
                                        i += 1;
                                    }
                                }
                            }
                        }
                        trace_recompute_mask();
                    } else if file_id == 20 {
                        CFG.lock_irqsave().kprobes.clear();
                        trace_recompute_mask();
                    } else if file_id == 22 {
                        CFG.lock_irqsave().uprobes.clear();
                        trace_recompute_mask();
                    }
                }
        }
        Ok(())
    }

    fn statfs(&self) -> (res: StatFs) {
        StatFs {
            fs_type: if self.is_debugfs { DEBUGFS_MAGIC } else { TRACEFS_MAGIC },
            bsize: 4096,
            blocks: 0,
            bfree: 0,
            files: 0,
            ffree: 0,
            namelen: 255,
        }
    }
}

// ---- /proc/kallsyms --------------------------------------------------------------------

pub fn proc_kallsyms() -> (res: String) {
    let restrict = KPTR_RESTRICT.load();
    let has_syslog = crate::perm::has(crate::perm::CAP_SYSLOG) || crate::perm::has(crate::perm::CAP_SYS_ADMIN);
    let show = kptr_visible(restrict, has_syslog);
    let syms = trace_ksyms();
    let mut base: u64 = 0;
    let mut has_min = false;
    let mut i: usize = 0;
    while i < syms.len()
        invariant i <= syms@.len(),
        decreases syms@.len() - i,
    {
        if !has_min || syms[i].1 < base {
            base = syms[i].1;
            has_min = true;
        }
        i += 1;
    }
    base = base & !0xfffu64;
    let mut s = String::new();
    push_hex_u64_padded(&mut s, if show { base } else { 0 }, 16, false);
    s.push_str(" T _text\n");
    i = 0;
    while i < syms.len()
        invariant i <= syms@.len(),
        decreases syms@.len() - i,
    {
        push_hex_u64_padded(&mut s, if show { syms[i].1 } else { 0 }, 16, false);
        s.push_str(" T ");
        s.push_str(syms[i].0);
        s.push('\n');
        i += 1;
    }
    let msyms = crate::module::kallsyms_entries();
    let mut mi: usize = 0;
    while mi < msyms.len()
        invariant mi <= msyms@.len(),
        decreases msyms@.len() - mi,
    {
        let (addr, ref sym, ref mod_name) = msyms[mi];
        push_hex_u64_padded(&mut s, if show { addr } else { 0 }, 16, false);
        s.push_str(" T ");
        s.push_str(sym.as_str());
        s.push_str("\t[");
        s.push_str(mod_name.as_str());
        s.push_str("]\n");
        mi += 1;
    }
    s
}

} // verus!
