#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <linux/perf_event.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

static void emit(const char *name, const char *status, const char *detail) {
    printf("OBS_CASE %s %s detail=%s\n", name, status, detail ? detail : "-");
    fflush(stdout);
}

static int read_str(const char *path, char *buf, size_t cap) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    size_t tot = 0;
    while (tot + 1 < cap) {
        ssize_t n = read(fd, buf + tot, cap - 1 - tot);
        if (n <= 0) break;
        tot += (size_t)n;
    }
    close(fd);
    buf[tot] = '\0';
    return (int)tot;
}

static int write_str(const char *path, const char *s) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) return -1;
    size_t len = strlen(s);
    ssize_t n = write(fd, s, len);
    close(fd);
    return (n == (ssize_t)len) ? 0 : -1;
}

static int sys_perf_event_open(struct perf_event_attr *attr, pid_t pid, int cpu, int group_fd, unsigned long flags) {
    return (int)syscall(__NR_perf_event_open, attr, pid, cpu, group_fd, flags);
}

__attribute__((noinline))
static uint64_t burn_stack_3(uint64_t x) {
    volatile uint64_t acc = x;
    for (int i = 0; i < 4000; i++) acc += (uint64_t)(i * 3 + 1);
    return acc;
}
__attribute__((noinline))
static uint64_t burn_stack_2(uint64_t x) { return burn_stack_3(x + 1); }
__attribute__((noinline))
static uint64_t burn_stack_1(uint64_t x) { return burn_stack_2(x + 2); }

static void test_pmu_and_perf(void) {
    char buf[4096];
    if (read_str("/proc/levia/pmu", buf, sizeof(buf)) < 0) {
        emit("pmu_proc", "FAIL", "missing /proc/levia/pmu");
        return;
    }
    if (!strstr(buf, "pmu_supported:") || !strstr(buf, "pmu_counters:")) {
        emit("pmu_proc", "FAIL", buf);
        return;
    }
    int pmu_sup = 0;
    const char *ps = strstr(buf, "pmu_supported:");
    if (ps) pmu_sup = atoi(ps + strlen("pmu_supported:"));
    if (pmu_sup != 1) {
        emit("pmu_proc", "FAIL", buf);
        return;
    }
    emit("pmu_proc", "PASS", "pmu_supported=1");

    // 1) HW cycles counter
    struct perf_event_attr pe;
    memset(&pe, 0, sizeof(pe));
    pe.size = sizeof(pe);
    pe.type = PERF_TYPE_HARDWARE;
    pe.config = PERF_COUNT_HW_CPU_CYCLES;
    int fd_cyc = sys_perf_event_open(&pe, 0, -1, -1, 0);
    if (fd_cyc < 0) {
        emit("pmu_hw_cycles", "FAIL", strerror(errno));
        return;
    }
    uint64_t c1 = 0, c2 = 0;
    read(fd_cyc, &c1, sizeof(c1));
    volatile uint64_t sink = burn_stack_1(10);
    (void)sink;
    read(fd_cyc, &c2, sizeof(c2));
    close(fd_cyc);
    if (c2 > c1 && c2 > 0) {
        char d[64];
        snprintf(d, sizeof(d), "c1=%llu,c2=%llu", (unsigned long long)c1, (unsigned long long)c2);
        emit("pmu_hw_cycles", "PASS", d);
    } else {
        char d[64];
        snprintf(d, sizeof(d), "non-monotonic c1=%llu c2=%llu", (unsigned long long)c1, (unsigned long long)c2);
        emit("pmu_hw_cycles", "FAIL", d);
    }

    // 2) PERF_TYPE_RAW (ARMv8 event 0x11 CPU_CYCLES on programmable PMEVCNTR0_EL0)
    memset(&pe, 0, sizeof(pe));
    pe.size = sizeof(pe);
    pe.type = PERF_TYPE_RAW;
    pe.config = 0x11;
    int fd_raw = sys_perf_event_open(&pe, 0, -1, -1, 0);
    if (fd_raw < 0) {
        emit("pmu_raw_inst", "FAIL", strerror(errno));
    } else {
        uint64_t r1 = 0, r2 = 0;
        read(fd_raw, &r1, sizeof(r1));
        sink = burn_stack_1(20);
        read(fd_raw, &r2, sizeof(r2));
        close(fd_raw);
        if (r2 > r1) {
            char d[64];
            snprintf(d, sizeof(d), "r1=%llu,r2=%llu", (unsigned long long)r1, (unsigned long long)r2);
            emit("pmu_raw_inst", "PASS", d);
        } else {
            emit("pmu_raw_inst", "FAIL", "no increment");
        }
    }

    // 3) Sampling + PERF_SAMPLE_CALLCHAIN via mmap ring
    memset(&pe, 0, sizeof(pe));
    pe.size = sizeof(pe);
    pe.type = PERF_TYPE_SOFTWARE;
    pe.config = PERF_COUNT_SW_CPU_CLOCK;
    pe.sample_period = 1000000; // 1ms
    pe.sample_type = PERF_SAMPLE_IP | PERF_SAMPLE_TID | PERF_SAMPLE_TIME | PERF_SAMPLE_CALLCHAIN | PERF_SAMPLE_PERIOD;
    int fd_samp = sys_perf_event_open(&pe, 0, -1, -1, 0);
    if (fd_samp < 0) {
        emit("pmu_callchain_sample", "FAIL", strerror(errno));
        return;
    }
    void *ring = mmap(NULL, 2 * 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd_samp, 0);
    if (ring == MAP_FAILED) {
        emit("pmu_callchain_sample", "FAIL", "mmap failed");
        close(fd_samp);
        return;
    }
    for (int k = 0; k < 2500; k++) {
        sink = burn_stack_1((uint64_t)k);
    }
    struct perf_event_mmap_page *hdr = (struct perf_event_mmap_page *)ring;
    __sync_synchronize();
    uint64_t head = hdr->data_head;
    uint8_t *data = (uint8_t *)ring + 4096;
    uint64_t off = 0;
    int got_samples = 0;
    uint64_t max_chain = 0;
    while (off + sizeof(struct perf_event_header) <= head && off + sizeof(struct perf_event_header) <= 4096) {
        struct perf_event_header *eh = (struct perf_event_header *)(data + off);
        if (eh->size < sizeof(struct perf_event_header) || off + eh->size > 4096) break;
        if (eh->type == PERF_RECORD_SAMPLE && eh->size >= sizeof(struct perf_event_header) + 24) {
            got_samples++;
            uint64_t *vals = (uint64_t *)(data + off + sizeof(struct perf_event_header));
            // layout: ip, pid/tid, time, nr, ips..., period
            uint64_t nr = vals[3];
            if (nr > max_chain) max_chain = nr;
        }
        off += eh->size;
    }
    munmap(ring, 2 * 4096);
    close(fd_samp);
    if (got_samples > 0 && max_chain > 0) {
        char d[64];
        snprintf(d, sizeof(d), "samples=%d,max_chain=%llu", got_samples, (unsigned long long)max_chain);
        emit("pmu_callchain_sample", "PASS", d);
    } else {
        char d[64];
        snprintf(d, sizeof(d), "head=%llu,samples=%d,chain=%llu",
                 (unsigned long long)head, got_samples, (unsigned long long)max_chain);
        emit("pmu_callchain_sample", "FAIL", d);
    }
}

static pthread_mutex_t g_test_mtx = PTHREAD_MUTEX_INITIALIZER;
static void *lock_worker(void *arg) {
    (void)arg;
    for (int i = 0; i < 100; i++) {
        pthread_mutex_lock(&g_test_mtx);
        volatile int x = getpid();
        (void)x;
        pthread_mutex_unlock(&g_test_mtx);
    }
    return NULL;
}

static void test_lockstat_and_syscalls(void) {
    if (write_str("/proc/levia/lockstat", "reset\n") != 0 ||
        write_str("/proc/levia/lockstat", "1\n") != 0) {
        emit("lockstat", "FAIL", "cannot enable /proc/levia/lockstat");
    } else {
        pthread_t th[2];
        for (int i = 0; i < 2; i++) pthread_create(&th[i], NULL, lock_worker, NULL);
        for (int i = 0; i < 2; i++) pthread_join(th[i], NULL);
        char *buf = malloc(32768);
        int n = read_str("/proc/levia/lockstat", buf, 32768);
        int ok = (n > 0 && strstr(buf, "enabled=1") && strstr(buf, "acq=") && strstr(buf, "hold_ns="));
        emit("lockstat", ok ? "PASS" : "FAIL", ok ? "recorded" : "missing fields");
        free(buf);
        write_str("/proc/levia/lockstat", "0\n");
        write_str("/proc/levia/lockstat", "reset\n");
    }

    if (write_str("/proc/levia/syscalls", "reset\n") != 0 ||
        write_str("/proc/levia/syscalls", "1\n") != 0) {
        emit("syscall_hist", "FAIL", "cannot enable /proc/levia/syscalls");
    } else {
        for (int i = 0; i < 120; i++) (void)getpid();
        for (int i = 0; i < 4; i++) (void)close(9999);
        char *buf = malloc(32768);
        int n = read_str("/proc/levia/syscalls", buf, 32768);
        int ok = (n > 0 && strstr(buf, "enabled=1") && strstr(buf, "nr=172 count=") &&
                  strstr(buf, "hist=") && strstr(buf, "nr=57 ") && strstr(buf, " err="));
        emit("syscall_hist", ok ? "PASS" : "FAIL", ok ? "nr172+nr57" : "missing histogram");
        free(buf);
        write_str("/proc/levia/syscalls", "0\n");
        write_str("/proc/levia/syscalls", "reset\n");
    }
}

static void test_rusage_and_proc(void) {
    char *m = mmap(NULL, 64 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m != MAP_FAILED) {
        for (int i = 0; i < 64; i++) m[i * 4096] = (char)i;
        munmap(m, 64 * 4096);
    }
    int pfd[2];
    if (pipe(pfd) == 0) {
        char io_buf[128];
        memset(io_buf, 'A', sizeof(io_buf));
        write(pfd[1], io_buf, sizeof(io_buf));
        read(pfd[0], io_buf, sizeof(io_buf));
        close(pfd[0]);
        close(pfd[1]);
    }
    usleep(5000);
    usleep(5000);

    struct rusage ru;
    memset(&ru, 0, sizeof(ru));
    if (getrusage(RUSAGE_SELF, &ru) == 0 && ru.ru_minflt >= 64 && ru.ru_nvcsw >= 2) {
        char d[96];
        snprintf(d, sizeof(d), "minflt=%ld,nvcsw=%ld", ru.ru_minflt, ru.ru_nvcsw);
        emit("rusage_self", "PASS", d);
    } else {
        char d[96];
        snprintf(d, sizeof(d), "minflt=%ld,nvcsw=%ld", ru.ru_minflt, ru.ru_nvcsw);
        emit("rusage_self", "FAIL", d);
    }

    pid_t ch = fork();
    if (ch == 0) {
        char *cm = mmap(NULL, 16 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (cm != MAP_FAILED) {
            for (int i = 0; i < 16; i++) cm[i * 4096] = 1;
            munmap(cm, 16 * 4096);
        }
        usleep(4000);
        _exit(0);
    }
    struct rusage cru;
    int st = 0;
    wait4(ch, &st, 0, &cru);
    if (cru.ru_minflt >= 16 && cru.ru_nvcsw >= 1) {
        emit("rusage_wait4_child", "PASS", "child minflt+nvcsw populated");
    } else {
        char d[96];
        snprintf(d, sizeof(d), "c_minflt=%ld,c_nvcsw=%ld", cru.ru_minflt, cru.ru_nvcsw);
        emit("rusage_wait4_child", "FAIL", d);
    }

    char buf[4096];
    int ok_status = read_str("/proc/self/status", buf, sizeof(buf)) > 0 && strstr(buf, "\nvoluntary_ctxt_switches:\t") && !strstr(buf, "\nvoluntary_ctxt_switches:\t0\n");
    int ok_sched = read_str("/proc/self/sched", buf, sizeof(buf)) > 0 && strstr(buf, "se.sum_exec_runtime") && strstr(buf, "last_blocked_pc");
    int ok_sstat = read_str("/proc/self/schedstat", buf, sizeof(buf)) > 0 && strchr(buf, ' ') != NULL;
    int ok_io = read_str("/proc/self/io", buf, sizeof(buf)) > 0 && strstr(buf, "rchar: ") && !strstr(buf, "rchar: 0\n");
    if (ok_status && ok_sched && ok_sstat && ok_io) {
        emit("proc_sched_io", "PASS", "status+sched+schedstat+io");
    } else {
        char d[96];
        snprintf(d, sizeof(d), "status=%d,sched=%d,schedstat=%d,io=%d", ok_status, ok_sched, ok_sstat, ok_io);
        emit("proc_sched_io", "FAIL", d);
    }
}

static uint32_t g_futex_word = 0;
static void *futex_waker_fn(void *arg) {
    (void)arg;
    usleep(5000);
    __atomic_store_n(&g_futex_word, 1, __ATOMIC_SEQ_CST);
    syscall(__NR_futex, &g_futex_word, FUTEX_WAKE, 1, NULL, NULL, 0);
    return NULL;
}

static void test_tracepoints_power_cgroup(void) {
    mount("tracefs", "/sys/kernel/tracing", "tracefs", 0, NULL);
    mount("cgroup2", "/sys/fs/cgroup", "cgroup2", 0, NULL);
    const char *events[] = {
        "/sys/kernel/tracing/events/sched/sched_waking/format",
        "/sys/kernel/tracing/events/sched/sched_migrate_task/format",
        "/sys/kernel/tracing/events/sched/sched_stat_runtime/format",
        "/sys/kernel/tracing/events/sched/sched_blocked_reason/format",
        "/sys/kernel/tracing/events/sched/sched_util_clamp/format",
        "/sys/kernel/tracing/events/sched/sched_pelt_se/format",
        "/sys/kernel/tracing/events/irq/irq_handler_entry/format",
        "/sys/kernel/tracing/events/timer/hrtimer_expire_entry/format",
        "/sys/kernel/tracing/events/power/cpu_idle/format",
        "/sys/kernel/tracing/events/power/cpu_frequency/format",
        "/sys/kernel/tracing/events/power/wakeup_event/format",
        "/sys/kernel/tracing/events/vmscan/mm_vmscan_direct_reclaim_begin/format",
        "/sys/kernel/tracing/events/lock/lock_acquire/format",
        "/sys/kernel/tracing/events/ipc/ipc_causal_send/format",
        "/sys/kernel/tracing/events/binder/binder_transaction/format",
    };
    const char *missing = NULL;
    for (size_t i = 0; i < sizeof(events) / sizeof(events[0]); i++) {
        if (access(events[i], F_OK) != 0) {
            missing = events[i];
            break;
        }
    }
    emit("trace_formats", missing ? "FAIL" : "PASS", missing ? missing : "15/15 verified");

    // Enable tracepoints and clear ring
    write_str("/sys/kernel/tracing/trace", "");
    write_str("/sys/kernel/tracing/events/sched/sched_switch/enable", "1\n");
    write_str("/sys/kernel/tracing/events/sched/sched_waking/enable", "1\n");
    write_str("/sys/kernel/tracing/events/sched/sched_stat_runtime/enable", "1\n");
    write_str("/sys/kernel/tracing/events/power/cpu_idle/enable", "1\n");
    write_str("/sys/kernel/tracing/events/power/cpu_frequency/enable", "1\n");
    write_str("/sys/kernel/tracing/events/power/wakeup_event/enable", "1\n");
    write_str("/sys/kernel/tracing/events/irq/irq_handler_entry/enable", "1\n");
    write_str("/sys/kernel/tracing/events/timer/hrtimer_expire_entry/enable", "1\n");
    write_str("/sys/kernel/tracing/events/ipc/ipc_causal_send/enable", "1\n");
    write_str("/sys/kernel/tracing/events/ipc/ipc_causal_recv/enable", "1\n");
    write_str("/sys/kernel/tracing/tracing_on", "1\n");

    // Workload generating futex IPC, sleep/wakeup/idle, timers, unix socket, cpufreq change
    pthread_t fw;
    pthread_create(&fw, NULL, futex_waker_fn, NULL);
    while (__atomic_load_n(&g_futex_word, __ATOMIC_SEQ_CST) == 0) {
        syscall(__NR_futex, &g_futex_word, FUTEX_WAIT, 0, NULL, NULL, 0);
    }
    pthread_join(fw, NULL);

    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0) {
        char msg[16] = "levia-ipc";
        send(sv[0], msg, 9, 0);
        recv(sv[1], msg, sizeof(msg), 0);
        close(sv[0]);
        close(sv[1]);
    }

    // Sysfs cpufreq & cpuidle
    char sbuf[1024];
    int ok_idle = read_str("/sys/devices/system/cpu/cpu0/cpuidle/state0/name", sbuf, sizeof(sbuf)) > 0 && strstr(sbuf, "C0-WFI");
    int ok_opp = read_str("/sys/devices/system/cpu/cpu0/cpufreq/scaling_available_frequencies", sbuf, sizeof(sbuf)) > 0 && strstr(sbuf, "1800000");
    write_str("/sys/devices/system/cpu/cpu0/cpufreq/scaling_setspeed", "1800000\n");
    int ok_cur = read_str("/sys/devices/system/cpu/cpu0/cpufreq/scaling_cur_freq", sbuf, sizeof(sbuf)) > 0 && strstr(sbuf, "1800000");
    int ok_trans = read_str("/sys/devices/system/cpu/cpu0/cpufreq/stats/total_trans", sbuf, sizeof(sbuf)) > 0 && atoi(sbuf) >= 1;
    emit("sysfs_idle_freq", (ok_idle && ok_opp && ok_cur && ok_trans) ? "PASS" : "FAIL",
         (ok_idle && ok_opp && ok_cur && ok_trans) ? "cpuidle+cpufreq_ok" : sbuf);

    // Wakeups
    usleep(8000);
    int ok_w = read_str("/proc/levia/wakeups", sbuf, sizeof(sbuf)) > 0 && strstr(sbuf, "wake_futex:\t");
    emit("proc_wakeups", ok_w ? "PASS" : "FAIL", "present");

    // Cgroup telemetry
    char cg_e[64] = {0}, cg_z[128] = {0}, cg_w[64] = {0}, cg_st[512] = {0};
    int r_e = read_str("/sys/fs/cgroup/cpu.energy_uj", cg_e, sizeof(cg_e));
    int r_z = read_str("/sys/fs/cgroup/memory.zram_refaults", cg_z, sizeof(cg_z));
    int r_w = read_str("/sys/fs/cgroup/wakeup.count", cg_w, sizeof(cg_w));
    int r_s = read_str("/sys/fs/cgroup/cpu.stat", cg_st, sizeof(cg_st));
    long long ej = atoll(cg_e);
    if (r_e > 0 && ej > 0 && r_z > 0 && r_w > 0 && r_s > 0 && strstr(cg_st, "energy_uj ")) {
        char d[64];
        snprintf(d, sizeof(d), "energy_uj=%lld,wakeup=%lld", ej, atoll(cg_w));
        emit("cgroup_energy", "PASS", d);
    } else {
        emit("cgroup_energy", "FAIL", cg_st);
    }

    write_str("/sys/kernel/tracing/tracing_on", "0\n");
    char *tr = malloc(65536);
    int tn = read_str("/sys/kernel/tracing/trace", tr, 65536);
    if (tn > 0) {
        int has_sw = strstr(tr, "sched_switch:") != NULL;
        int has_wk = strstr(tr, "sched_waking:") != NULL;
        int has_fr = strstr(tr, "cpu_frequency:") != NULL;
        int has_ip = strstr(tr, "ipc_causal_send:") != NULL;
        int has_ir = strstr(tr, "irq_handler_entry:") != NULL;
        if (has_sw && has_wk && has_fr && has_ip && has_ir) {
            emit("trace_events_live", "PASS", "switch+waking+freq+ipc+irq");
        } else {
            char d[96];
            snprintf(d, sizeof(d), "sw=%d,wk=%d,fr=%d,ipc=%d,irq=%d", has_sw, has_wk, has_fr, has_ip, has_ir);
            emit("trace_events_live", "FAIL", d);
        }
        printf("===TRACE_BEGIN===\n%.*s\n===TRACE_END===\n", tn > 16384 ? 16384 : tn, tr);
    } else {
        emit("trace_events_live", "FAIL", "empty trace");
    }
    free(tr);
}

int main(void) {
    test_pmu_and_perf();
    test_lockstat_and_syscalls();
    test_rusage_and_proc();
    test_tracepoints_power_cgroup();
    printf("OBS_PROBE_DONE\n");
    fflush(stdout);
    return 0;
}
