#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef __NR_sched_setattr
#define __NR_sched_setattr 274
#endif
#ifndef __NR_sched_getattr
#define __NR_sched_getattr 275
#endif
#ifndef SCHED_DEADLINE
#define SCHED_DEADLINE 6
#endif
#ifndef SCHED_FLAG_UTIL_CLAMP_MIN
#define SCHED_FLAG_UTIL_CLAMP_MIN 0x20ULL
#endif
#ifndef SCHED_FLAG_UTIL_CLAMP_MAX
#define SCHED_FLAG_UTIL_CLAMP_MAX 0x40ULL
#endif

struct k_sched_attr {
    uint32_t size;
    uint32_t sched_policy;
    uint64_t sched_flags;
    int32_t sched_nice;
    uint32_t sched_priority;
    uint64_t sched_runtime;
    uint64_t sched_deadline;
    uint64_t sched_period;
    uint32_t sched_util_min;
    uint32_t sched_util_max;
};

static void emit(const char *name, const char *status, const char *detail) {
    printf("EAS_CASE %s %s detail=%s\n", name, status, detail ? detail : "");
    fflush(stdout);
}

static int read_str(const char *path, char *buf, size_t n) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    size_t tot = 0;
    while (tot + 1 < n) {
        ssize_t r = read(fd, buf + tot, n - 1 - tot);
        if (r <= 0) break;
        tot += (size_t)r;
    }
    close(fd);
    buf[tot] = '\0';
    return (int)tot;
}

static int write_str(const char *path, const char *s) {
    int fd = open(path, O_WRONLY | O_TRUNC);
    if (fd < 0) fd = open(path, O_WRONLY);
    if (fd < 0) return -1;
    ssize_t w = write(fd, s, strlen(s));
    int saved = errno;
    close(fd);
    errno = saved;
    return w >= 0 ? 0 : -1;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static pid_t my_tid(void) {
    return (pid_t)syscall(__NR_gettid);
}

static int cur_cpu(void) {
    unsigned cpu = 0, node = 0;
    if (syscall(__NR_getcpu, &cpu, &node, NULL) == 0) {
        return (int)cpu;
    }
    return sched_getcpu();
}

static int set_uclamp(pid_t pid, uint32_t umin, uint32_t umax) {
    struct k_sched_attr a;
    memset(&a, 0, sizeof(a));
    a.size = sizeof(a);
    a.sched_policy = SCHED_OTHER;
    a.sched_flags = SCHED_FLAG_UTIL_CLAMP_MIN | SCHED_FLAG_UTIL_CLAMP_MAX;
    a.sched_util_min = umin;
    a.sched_util_max = umax;
    return (int)syscall(__NR_sched_setattr, pid, &a, 0);
}

static int pin_cpu(int cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    return sched_setaffinity(0, sizeof(set), &set);
}

static long parse_sched_kv(const char *txt, const char *key) {
    const char *p = strstr(txt, key);
    if (!p) return -1;
    p += strlen(key);
    while (*p == ' ' || *p == '\t' || *p == ':') p++;
    return strtol(p, NULL, 10);
}

/* Case 1: topology sysfs & /proc/levia/eas */
static void test_topology_sysfs(void) {
    char b0[64] = {0}, b1[64] = {0}, b2[64] = {0}, b3[64] = {0};
    char c0[32] = {0}, c2[32] = {0}, eas[1024] = {0};
    int r0 = read_str("/sys/devices/system/cpu/cpu0/cpu_capacity", b0, sizeof(b0));
    int r1 = read_str("/sys/devices/system/cpu/cpu1/cpu_capacity", b1, sizeof(b1));
    int r2 = read_str("/sys/devices/system/cpu/cpu2/cpu_capacity", b2, sizeof(b2));
    int r3 = read_str("/sys/devices/system/cpu/cpu3/cpu_capacity", b3, sizeof(b3));
    read_str("/sys/devices/system/cpu/cpu0/topology/cluster_id", c0, sizeof(c0));
    read_str("/sys/devices/system/cpu/cpu2/topology/cluster_id", c2, sizeof(c2));
    int reas = read_str("/proc/levia/eas", eas, sizeof(eas));
    long cap0 = atol(b0), cap1 = atol(b1), cap2 = atol(b2), cap3 = atol(b3);
    long cid0 = atol(c0), cid2 = atol(c2);
    if (r0 > 0 && r1 > 0 && r2 > 0 && r3 > 0 && cap0 == 384 && cap1 == 384 && cap2 == 1024 && cap3 == 1024
        && cid0 == 0 && cid2 == 1 && reas > 0 && strstr(eas, "profile=biglittle")) {
        char d[96];
        snprintf(d, sizeof(d), "caps=%ld,%ld,%ld,%ld clusters=%ld,%ld", cap0, cap1, cap2, cap3, cid0, cid2);
        emit("topology_sysfs", "PASS", d);
    } else {
        char d[128];
        snprintf(d, sizeof(d), "caps=%ld,%ld,%ld,%ld cids=%ld,%ld eas=%d", cap0, cap1, cap2, cap3, cid0, cid2, reas);
        emit("topology_sysfs", "FAIL", d);
    }
}

/* Case 2: PELT utilization tracking */
static volatile long g_pelt_peak = 0;
static volatile long g_pelt_after_sleep = 0;
static volatile long g_pelt_est = -1;
static volatile int g_pelt_stop = 0;

static void *pelt_worker_fn(void *arg) {
    pid_t *out_tid = (pid_t *)arg;
    *out_tid = my_tid();
    set_uclamp(0, 800, 1024);
    uint64_t t0 = now_ns();
    volatile uint64_t sink = 0;
    while (now_ns() - t0 < 85000000ULL) {
        for (int i = 0; i < 4000; i++) sink += (uint64_t)i;
    }
    char path[64], buf[2048];
    snprintf(path, sizeof(path), "/proc/self/task/%d/sched", *out_tid);
    if (read_str(path, buf, sizeof(buf)) > 0) {
        g_pelt_peak = parse_sched_kv(buf, "se.avg.util_avg");
    }
    usleep(85000);
    if (read_str(path, buf, sizeof(buf)) > 0) {
        g_pelt_after_sleep = parse_sched_kv(buf, "se.avg.util_avg");
        g_pelt_est = parse_sched_kv(buf, "se.avg.util_est");
    }
    (void)sink;
    g_pelt_stop = 1;
    return NULL;
}

static void test_pelt_util_tracking(void) {
    pthread_t th;
    pid_t tid = 0;
    pthread_create(&th, NULL, pelt_worker_fn, &tid);
    pthread_join(th, NULL);
    long est = g_pelt_est;
    char d[96];
    snprintf(d, sizeof(d), "peak=%ld after_sleep=%ld util_est=%ld", g_pelt_peak, g_pelt_after_sleep, est);
    if (g_pelt_peak >= 200 && g_pelt_after_sleep >= 0 && g_pelt_after_sleep < (g_pelt_peak * 3) / 4 && est > 0) {
        emit("pelt_util_tracking", "PASS", d);
    } else {
        emit("pelt_util_tracking", "FAIL", d);
    }
}

/* Case 3: Verify vruntime uclamp hack was removed */
struct vr_arg {
    uint32_t umin;
    volatile uint64_t iters;
    int *ready;
    int *go;
    int *stop;
};

static void *vr_worker_fn(void *p) {
    struct vr_arg *a = (struct vr_arg *)p;
    pin_cpu(2);
    set_uclamp(0, a->umin, 1024);
    __atomic_fetch_add(a->ready, 1, __ATOMIC_SEQ_CST);
    while (!__atomic_load_n(a->go, __ATOMIC_ACQUIRE)) usleep(500);
    while (!__atomic_load_n(a->stop, __ATOMIC_ACQUIRE)) {
        for (int k = 0; k < 200; k++) {
            __asm__ volatile("" ::: "memory");
        }
        a->iters++;
    }
    return NULL;
}

static void test_vruntime_no_uclamp_hack(void) {
    int ready = 0, go = 0, stop = 0;
    struct vr_arg a0 = { 0, 0, &ready, &go, &stop };
    struct vr_arg a1 = { 128, 0, &ready, &go, &stop };
    pthread_t t0, t1;
    pthread_create(&t0, NULL, vr_worker_fn, &a0);
    pthread_create(&t1, NULL, vr_worker_fn, &a1);
    while (__atomic_load_n(&ready, __ATOMIC_ACQUIRE) < 2) usleep(1000);
    __atomic_store_n(&go, 1, __ATOMIC_RELEASE);
    usleep(120000);
    __atomic_store_n(&stop, 1, __ATOMIC_RELEASE);
    pthread_join(t0, NULL);
    pthread_join(t1, NULL);
    double ratio = a1.iters ? ((double)a0.iters / (double)a1.iters) : 0.0;
    char d[96];
    snprintf(d, sizeof(d), "u0=%llu u128=%llu ratio=%.2f",
             (unsigned long long)a0.iters, (unsigned long long)a1.iters, ratio);
    if (a0.iters > 100 && a1.iters > 100 && ratio >= 0.60 && ratio <= 1.65) {
        emit("vruntime_no_uclamp_hack", "PASS", d);
    } else {
        emit("vruntime_no_uclamp_hack", "FAIL", d);
    }
}

/* Cases 4 & 5: EAS high uclamp_min -> BIG cores, low uclamp_max -> LITTLE cores */
struct steer_arg {
    uint32_t umin;
    uint32_t umax;
    int start_cpu;
    int big_cnt;
    int little_cnt;
};

static void *steer_worker_fn(void *p) {
    struct steer_arg *a = (struct steer_arg *)p;
    pin_cpu(a->start_cpu);
    usleep(3000);
    cpu_set_t all;
    CPU_ZERO(&all);
    for (int c = 0; c < 4; c++) CPU_SET(c, &all);
    sched_setaffinity(0, sizeof(all), &all);
    set_uclamp(0, a->umin, a->umax);
    usleep(5000);
    volatile uint64_t s = 0;
    for (int i = 0; i < 200; i++) {
        for (int k = 0; k < 20000; k++) s += (uint64_t)k;
        int c = cur_cpu();
        if (c >= 2) a->big_cnt++;
        else a->little_cnt++;
        usleep(400);
    }
    (void)s;
    return NULL;
}

static void test_eas_uclamp_steering(void) {
    struct steer_arg hi = { 800, 1024, 0, 0, 0 };
    pthread_t th;
    pthread_create(&th, NULL, steer_worker_fn, &hi);
    pthread_join(th, NULL);
    char d1[64];
    snprintf(d1, sizeof(d1), "big=%d little=%d", hi.big_cnt, hi.little_cnt);
    emit("eas_high_uclamp_big_core", hi.big_cnt >= 180 ? "PASS" : "FAIL", d1);

    struct steer_arg lo = { 0, 256, 2, 0, 0 };
    pthread_create(&th, NULL, steer_worker_fn, &lo);
    pthread_join(th, NULL);
    char d2[64];
    snprintf(d2, sizeof(d2), "little=%d big=%d", lo.little_cnt, lo.big_cnt);
    emit("eas_low_uclamp_little_core", lo.little_cnt >= 180 ? "PASS" : "FAIL", d2);
}

/* Case 6: cgroup v2 cpu.uclamp.{min,max} steering */
struct cg_arg {
    volatile int stop;
    volatile int big;
    volatile int little;
    volatile int total;
};

static void *cg_worker_fn(void *p) {
    struct cg_arg *a = (struct cg_arg *)p;
    while (!a->stop) {
        volatile uint64_t s = 0;
        for (int k = 0; k < 25000; k++) s += (uint64_t)k;
        (void)s;
        int c = cur_cpu();
        if (c >= 2) __atomic_fetch_add(&a->big, 1, __ATOMIC_RELAXED);
        else __atomic_fetch_add(&a->little, 1, __ATOMIC_RELAXED);
        __atomic_fetch_add(&a->total, 1, __ATOMIC_RELAXED);
        usleep(400);
    }
    return NULL;
}

static void test_eas_cgroup_steer(void) {
    mkdir("/sys/fs/cgroup/eas_big", 0755);
    mkdir("/sys/fs/cgroup/eas_lit", 0755);
    write_str("/sys/fs/cgroup/cgroup.subtree_control", "+cpu\n");
    write_str("/sys/fs/cgroup/eas_big/cpu.uclamp.min", "80.00\n");
    write_str("/sys/fs/cgroup/eas_big/cpu.uclamp.max", "max\n");
    write_str("/sys/fs/cgroup/eas_lit/cpu.uclamp.min", "0\n");
    write_str("/sys/fs/cgroup/eas_lit/cpu.uclamp.max", "25.00\n");

    pid_t pid = fork();
    if (pid == 0) {
        struct cg_arg a = { 0, 0, 0, 0 };
        pthread_t th;
        pthread_create(&th, NULL, cg_worker_fn, &a);
        usleep(120000);
        int b1 = __atomic_load_n(&a.big, __ATOMIC_RELAXED);
        int t1 = __atomic_load_n(&a.total, __ATOMIC_RELAXED);
        char pid_s[32];
        snprintf(pid_s, sizeof(pid_s), "%d\n", getpid());
        write_str("/sys/fs/cgroup/eas_lit/cgroup.procs", pid_s);
        usleep(15000);
        __atomic_store_n(&a.big, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&a.little, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&a.total, 0, __ATOMIC_RELAXED);
        usleep(120000);
        int l2 = __atomic_load_n(&a.little, __ATOMIC_RELAXED);
        int t2 = __atomic_load_n(&a.total, __ATOMIC_RELAXED);
        a.stop = 1;
        pthread_join(th, NULL);
        int ok = (t1 >= 10 && b1 * 100 >= t1 * 80 && t2 >= 10 && l2 * 100 >= t2 * 80);
        printf("CG_STEER_RES b=%d/%d l=%d/%d ok=%d\n", b1, t1, l2, t2, ok);
        _exit(ok ? 0 : 1);
    }
    char pid_s[32];
    snprintf(pid_s, sizeof(pid_s), "%d\n", pid);
    write_str("/sys/fs/cgroup/eas_big/cgroup.procs", pid_s);
    int st = 0;
    waitpid(pid, &st, 0);
    char d[32];
    snprintf(d, sizeof(d), "wstatus=0x%x", st);
    emit("eas_cgroup_uclamp_steer", (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? "PASS" : "FAIL", d);
}

/* Case 7: schedutil frequency scaling */
struct su_burn_arg {
    int cpu;
    uint32_t umin;
    uint32_t umax;
    volatile int stop;
};

static void *su_burn_fn(void *p) {
    struct su_burn_arg *a = (struct su_burn_arg *)p;
    pin_cpu(a->cpu);
    set_uclamp(0, a->umin, a->umax);
    volatile uint64_t x = 1;
    while (!__atomic_load_n(&a->stop, __ATOMIC_ACQUIRE)) {
        x = x * 1103515245ULL + 12345ULL;
    }
    return (void *)(uintptr_t)x;
}

static void test_schedutil_freq_scaling(void) {
    char gov0[32] = {0}, gov2[32] = {0};
    read_str("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor", gov0, sizeof(gov0));
    read_str("/sys/devices/system/cpu/cpu2/cpufreq/scaling_governor", gov2, sizeof(gov2));

    // Continuous high-uclamp load on BIG cpu2 should keep BIG cluster at 2400000 kHz
    struct su_burn_arg hi = { 2, 900, 1024, 0 };
    pthread_t th;
    pthread_create(&th, NULL, su_burn_fn, &hi);
    usleep(25000);
    char f_big[32] = {0}, trans_big[32] = {0};
    read_str("/sys/devices/system/cpu/cpu2/cpufreq/scaling_cur_freq", f_big, sizeof(f_big));
    read_str("/sys/devices/system/cpu/cpu2/cpufreq/stats/total_trans", trans_big, sizeof(trans_big));
    __atomic_store_n(&hi.stop, 1, __ATOMIC_RELEASE);
    pthread_join(th, NULL);

    // Continuous constrained load on LITTLE cpu0 stays <= 1000000 kHz
    struct su_burn_arg lo = { 0, 0, 150, 0 };
    pthread_create(&th, NULL, su_burn_fn, &lo);
    usleep(25000);
    char f_lit[32] = {0};
    read_str("/sys/devices/system/cpu/cpu0/cpufreq/scaling_cur_freq", f_lit, sizeof(f_lit));
    __atomic_store_n(&lo.stop, 1, __ATOMIC_RELEASE);
    pthread_join(th, NULL);

    long fb = atol(f_big), fl = atol(f_lit), tb = atol(trans_big);
    char d[96];
    snprintf(d, sizeof(d), "gov=%s big_khz=%ld lit_khz=%ld trans=%ld",
             strstr(gov2, "schedutil") ? "schedutil" : gov2, fb, fl, tb);
    if (strstr(gov0, "schedutil") && strstr(gov2, "schedutil") && fb >= 1800000 && fl <= 1000000 && tb >= 1) {
        emit("schedutil_freq_scaling", "PASS", d);
    } else {
        emit("schedutil_freq_scaling", "FAIL", d);
    }
}

/* Case 8: ADPF frame-hint boost & decay */
struct adpf_w_arg {
    volatile int ready;
    volatile int stop;
    pid_t tid;
    volatile int big;
    volatile int tot;
};

static void *adpf_worker_fn(void *p) {
    struct adpf_w_arg *a = (struct adpf_w_arg *)p;
    a->tid = my_tid();
    pin_cpu(0);
    usleep(2000);
    cpu_set_t all;
    CPU_ZERO(&all);
    for (int c = 0; c < 4; c++) CPU_SET(c, &all);
    sched_setaffinity(0, sizeof(all), &all);
    __atomic_store_n(&a->ready, 1, __ATOMIC_RELEASE);
    while (!__atomic_load_n(&a->stop, __ATOMIC_ACQUIRE)) {
        volatile uint64_t s = 0;
        for (int k = 0; k < 25000; k++) s += (uint64_t)k;
        (void)s;
        if (cur_cpu() >= 2) __atomic_fetch_add(&a->big, 1, __ATOMIC_RELAXED);
        __atomic_fetch_add(&a->tot, 1, __ATOMIC_RELAXED);
        usleep(400);
    }
    return NULL;
}

static void test_adpf_renderthread_boost(void) {
    struct adpf_w_arg a = { 0, 0, 0, 0, 0 };
    pthread_t th;
    pthread_create(&th, NULL, adpf_worker_fn, &a);
    while (!__atomic_load_n(&a.ready, __ATOMIC_ACQUIRE)) usleep(500);

    char cmd[128], buf[1024];
    snprintf(cmd, sizeof(cmd), "create 1 8333333 %d\n", a.tid);
    write_str("/proc/levia/adpf", cmd);
    for (int i = 0; i < 6; i++) {
        write_str("/proc/levia/adpf", "actual 1 14000000\n");
    }
    read_str("/proc/levia/adpf", buf, sizeof(buf));
    long boost_hi = parse_sched_kv(buf, "boost_uclamp_min=");

    __atomic_store_n(&a.big, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&a.tot, 0, __ATOMIC_RELAXED);
    usleep(80000);
    int b = __atomic_load_n(&a.big, __ATOMIC_RELAXED);
    int t = __atomic_load_n(&a.tot, __ATOMIC_RELAXED);

    for (int i = 0; i < 10; i++) {
        write_str("/proc/levia/adpf", "actual 1 3000000\n");
    }
    read_str("/proc/levia/adpf", buf, sizeof(buf));
    long boost_lo = parse_sched_kv(buf, "boost_uclamp_min=");
    write_str("/proc/levia/adpf", "close 1\n");

    __atomic_store_n(&a.stop, 1, __ATOMIC_RELEASE);
    pthread_join(th, NULL);

    char d[96];
    snprintf(d, sizeof(d), "boost_hi=%ld boost_lo=%ld big=%d/%d", boost_hi, boost_lo, b, t);
    if (boost_hi >= 512 && boost_lo < boost_hi && t >= 5 && b * 100 >= t * 80) {
        emit("adpf_renderthread_boost", "PASS", d);
    } else {
        emit("adpf_renderthread_boost", "FAIL", d);
    }
}

/* Shared background hogs for Cases 9 & 10 */
static volatile int g_hogs_stop = 0;
static void *hog_fn(void *arg) {
    (void)arg;
    set_uclamp(0, 0, 256);
    setpriority(0, 0, 10);
    volatile uint64_t x = 1;
    while (!__atomic_load_n(&g_hogs_stop, __ATOMIC_ACQUIRE)) {
        x = x * 1664525ULL + 1013904223ULL;
    }
    return (void *)(uintptr_t)x;
}

/* Case 9: SCHED_DEADLINE UI frame pacing */
static void *dl_ui_fn(void *arg) {
    int *ok_out = (int *)arg;
    struct k_sched_attr a, ga;
    memset(&a, 0, sizeof(a));
    a.size = sizeof(a);
    a.sched_policy = SCHED_DEADLINE;
    a.sched_runtime = 2000000ULL;
    a.sched_deadline = 8000000ULL;
    a.sched_period = 8000000ULL;
    if (syscall(__NR_sched_setattr, 0, &a, 0) != 0) {
        *ok_out = 0;
        return NULL;
    }
    memset(&ga, 0, sizeof(ga));
    ga.size = sizeof(ga);
    if (syscall(__NR_sched_getattr, 0, &ga, sizeof(ga), 0) != 0 || ga.sched_policy != SCHED_DEADLINE) {
        *ok_out = 0;
        return NULL;
    }
    int frames = 0;
    for (int f = 0; f < 16; f++) {
        volatile uint64_t s = 0;
        for (int k = 0; k < 2000; k++) s += (uint64_t)k;
        (void)s;
        frames++;
        usleep(3500);
    }
    struct k_sched_attr norm;
    memset(&norm, 0, sizeof(norm));
    norm.size = sizeof(norm);
    norm.sched_policy = SCHED_OTHER;
    syscall(__NR_sched_setattr, 0, &norm, 0);
    *ok_out = (frames == 16) ? 1 : 0;
    return NULL;
}

/* Case 10: Tier-0 p99 wakeup latency < 1 ms under saturation */
struct tier0_arg {
    uint32_t futex_word;
    uint64_t wake_ts;
    volatile int done;
    uint64_t lats_us[200];
    int big_hits;
};

static void *tier0_waiter_fn(void *p) {
    struct tier0_arg *a = (struct tier0_arg *)p;
    struct sched_param sp;
    sp.sched_priority = 40;
    sched_setscheduler(0, SCHED_FIFO, &sp);
    set_uclamp(0, 800, 1024);

    for (int i = 0; i < 200; i++) {
        while (__atomic_load_n(&a->futex_word, __ATOMIC_ACQUIRE) == 0) {
            syscall(__NR_futex, &a->futex_word, FUTEX_WAIT, 0, NULL, NULL, 0);
        }
        uint64_t t1 = now_ns();
        uint64_t t0 = __atomic_load_n(&a->wake_ts, __ATOMIC_ACQUIRE);
        a->lats_us[i] = (t1 > t0) ? (t1 - t0) / 1000ULL : 0;
        if (cur_cpu() >= 2) a->big_hits++;
        __atomic_store_n(&a->futex_word, 0, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&a->done, 1, __ATOMIC_RELEASE);
    return NULL;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void test_dl_and_tier0_latency(void) {
    pthread_t hogs[4];
    __atomic_store_n(&g_hogs_stop, 0, __ATOMIC_RELEASE);
    for (int i = 0; i < 4; i++) pthread_create(&hogs[i], NULL, hog_fn, NULL);
    usleep(5000);

    int dl_ok = 0;
    pthread_t dl_th;
    pthread_create(&dl_th, NULL, dl_ui_fn, &dl_ok);
    pthread_join(dl_th, NULL);
    emit("sched_deadline_ui_pacing", dl_ok ? "PASS" : "FAIL", dl_ok ? "16_frames_ok" : "setattr_or_getattr_fail");

    struct tier0_arg t0a;
    memset(&t0a, 0, sizeof(t0a));
    struct sched_param sp;
    sp.sched_priority = 50;
    sched_setscheduler(0, SCHED_FIFO, &sp);

    pthread_t wt;
    pthread_create(&wt, NULL, tier0_waiter_fn, &t0a);
    for (int i = 0; i < 200; i++) {
        usleep(400);
        while (__atomic_load_n(&t0a.futex_word, __ATOMIC_ACQUIRE) != 0) sched_yield();
        __atomic_store_n(&t0a.wake_ts, now_ns(), __ATOMIC_RELEASE);
        __atomic_store_n(&t0a.futex_word, 1, __ATOMIC_RELEASE);
        syscall(__NR_futex, &t0a.futex_word, FUTEX_WAKE, 1, NULL, NULL, 0);
        while (__atomic_load_n(&t0a.futex_word, __ATOMIC_ACQUIRE) != 0) sched_yield();
    }
    pthread_join(wt, NULL);

    sp.sched_priority = 0;
    sched_setscheduler(0, SCHED_OTHER, &sp);
    __atomic_store_n(&g_hogs_stop, 1, __ATOMIC_RELEASE);
    for (int i = 0; i < 4; i++) pthread_join(hogs[i], NULL);

    qsort(t0a.lats_us, 200, sizeof(uint64_t), cmp_u64);
    uint64_t p50 = t0a.lats_us[100];
    uint64_t p99 = t0a.lats_us[197];
    char d[96];
    snprintf(d, sizeof(d), "p50_us=%llu p99_us=%llu big_hits=%d/200",
             (unsigned long long)p50, (unsigned long long)p99, t0a.big_hits);
    emit("tier0_p99_wakeup_lt_1ms", p99 < 1000 ? "PASS" : "FAIL", d);
}

int main(void) {
    mount("proc", "/proc", "proc", 0, NULL);
    mount("sysfs", "/sys", "sysfs", 0, NULL);
    mount("cgroup2", "/sys/fs/cgroup", "cgroup2", 0, NULL);
    mount("tracefs", "/sys/kernel/tracing", "tracefs", 0, NULL);

    test_topology_sysfs();
    test_pelt_util_tracking();
    test_vruntime_no_uclamp_hack();
    test_eas_uclamp_steering();
    test_eas_cgroup_steer();
    test_schedutil_freq_scaling();
    test_adpf_renderthread_boost();
    test_dl_and_tier0_latency();

    write_str("/sys/kernel/tracing/trace", "");
    write_str("/sys/kernel/tracing/events/sched/sched_pelt_se/enable", "1\n");
    write_str("/sys/kernel/tracing/events/sched/sched_util_clamp/enable", "1\n");
    write_str("/sys/kernel/tracing/events/power/cpu_frequency/enable", "1\n");
    write_str("/sys/kernel/tracing/tracing_on", "1\n");
    set_uclamp(0, 850, 1024);
    usleep(8000);
    set_uclamp(0, 0, 256);
    usleep(8000);
    set_uclamp(0, 0, 1024);
    write_str("/sys/kernel/tracing/tracing_on", "0\n");

    char *tr = malloc(32768);
    if (tr) {
        int n = read_str("/sys/kernel/tracing/trace", tr, 32768);
        if (n > 0) {
            printf("===P3_TRACE_BEGIN===\n%.*s\n===P3_TRACE_END===\n", n > 16384 ? 16384 : n, tr);
        }
        free(tr);
    }
    printf("EAS_PROBE_DONE\n");
    fflush(stdout);
    return 0;
}
