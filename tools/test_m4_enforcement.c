#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/bpf.h>
#include <linux/filter.h>
#include <linux/netlink.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <time.h>
#include <unistd.h>

#ifndef __NR_init_module
#define __NR_init_module 105
#endif
#ifndef __NR_delete_module
#define __NR_delete_module 106
#endif
#ifndef __NR_finit_module
#define __NR_finit_module 273
#endif
#ifndef __NR_bpf
#define __NR_bpf 280
#endif
#ifndef __NR_mknodat
#define __NR_mknodat 33
#endif

#ifndef BPF_PROG_TYPE_KPROBE
#define BPF_PROG_TYPE_KPROBE 2
#endif
#ifndef BPF_PROG_TYPE_CGROUP_DEVICE
#define BPF_PROG_TYPE_CGROUP_DEVICE 15
#endif
#ifndef BPF_CGROUP_DEVICE
#define BPF_CGROUP_DEVICE 6
#endif
#ifndef BPF_PERF_EVENT
#define BPF_PERF_EVENT 41
#endif
#ifndef BPF_PROG_LOAD
#define BPF_PROG_LOAD 5
#endif
#ifndef BPF_PROG_ATTACH
#define BPF_PROG_ATTACH 8
#endif
#ifndef BPF_PROG_DETACH
#define BPF_PROG_DETACH 9
#endif
#ifndef BPF_LINK_CREATE
#define BPF_LINK_CREATE 28
#endif

#ifndef NETLINK_NETFILTER
#define NETLINK_NETFILTER 12
#endif

#define IPT_SO_SET_REPLACE      64
#define IPT_SO_GET_INFO         64
#define IPT_SO_GET_ENTRIES      65

#define IPT_ENTRY_HDR_LEN       112
#define XT_STD_TARGET_LEN       40
#define XT_ERR_TARGET_LEN       64

#define INSN_RAW(c, d, s, o, i) \
    ((struct bpf_insn){ .code = (c), .dst_reg = (d), .src_reg = (s), .off = (o), .imm = (i) })

static int g_fail = 0;

static void report_case(const char *name, int ok, const char *detail) {
    printf("M4_CASE %s %s detail=%s\n", name, ok ? "PASS" : "FAIL", detail ? detail : "");
    fflush(stdout);
    if (!ok) {
        g_fail = 1;
    }
}

static uint64_t now_ns(clockid_t clk) {
    struct timespec ts = {0, 0};
    clock_gettime(clk, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int write_str_file(const char *path, const char *val) {
    int fd = open(path, O_WRONLY | O_TRUNC);
    if (fd < 0) fd = open(path, O_WRONLY);
    if (fd < 0) return -errno;
    size_t len = strlen(val);
    ssize_t n = write(fd, val, len);
    int err = (n < 0) ? -errno : 0;
    close(fd);
    if (err == 0 && (size_t)n != len) return -EIO;
    return err;
}

static int read_str_file(const char *path, char *buf, size_t sz) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -errno;
    ssize_t n = read(fd, buf, sz - 1);
    int err = (n < 0) ? -errno : 0;
    close(fd);
    if (err < 0) return err;
    buf[n] = '\0';
    return (int)n;
}

/* ---------- Helper to build a minimal valid SELinux v30 binary policydb ---------- */
struct bin_buf {
    uint8_t *p;
    size_t len;
    size_t cap;
};

static void bb_push(struct bin_buf *b, const void *src, size_t n) {
    if (b->len + n > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 4096;
        while (nc < b->len + n) nc *= 2;
        b->p = realloc(b->p, nc);
        b->cap = nc;
    }
    memcpy(b->p + b->len, src, n);
    b->len += n;
}

static void bb_u16(struct bin_buf *b, uint16_t v) {
    uint8_t x[2] = { (uint8_t)(v & 0xff), (uint8_t)((v >> 8) & 0xff) };
    bb_push(b, x, 2);
}

static void bb_u32(struct bin_buf *b, uint32_t v) {
    uint8_t x[4] = {
        (uint8_t)(v & 0xff),
        (uint8_t)((v >> 8) & 0xff),
        (uint8_t)((v >> 16) & 0xff),
        (uint8_t)((v >> 24) & 0xff)
    };
    bb_push(b, x, 4);
}

static void bb_empty_ebitmap(struct bin_buf *b) {
    bb_u32(b, 64); /* mapsize */
    bb_u32(b, 0);  /* highbit */
    bb_u32(b, 0);  /* count */
}

static void bb_class(struct bin_buf *b, const char *cname, uint32_t val,
                     const char **pnames, uint32_t nperms) {
    bb_u32(b, (uint32_t)strlen(cname));
    bb_u32(b, 0);      /* comkey_len */
    bb_u32(b, val);    /* class datum value */
    bb_u32(b, nperms); /* perm nprim */
    bb_u32(b, nperms); /* perm nel */
    bb_u32(b, 0);      /* constraints_count (BEFORE cname!) */
    bb_push(b, cname, strlen(cname));
    for (uint32_t i = 0; i < nperms; i++) {
        bb_u32(b, (uint32_t)strlen(pnames[i]));
        bb_u32(b, i + 1);
        bb_push(b, pnames[i], strlen(pnames[i]));
    }
    bb_u32(b, 0); /* validatetrans_count */
    bb_u32(b, 0); /* default_user */
    bb_u32(b, 0); /* default_role */
    bb_u32(b, 0); /* default_range */
    bb_u32(b, 0); /* default_type (ver >= 28) */
}

static size_t build_test_policydb_v30(uint8_t **out_buf) {
    struct bin_buf b = {0};
    bb_u32(&b, 0xf97cff8cU); /* SELINUX_POLICYDB_MAGIC */
    bb_u32(&b, 8);
    bb_push(&b, "SE Linux", 8);
    bb_u32(&b, 30); /* ver = 30 */
    bb_u32(&b, 1);  /* cfg = MLS (bit 2 = deny_unknown -> 0 => deny_unknown=1!) */
    bb_u32(&b, 8);  /* nsym */
    bb_u32(&b, 7);  /* nocon */
    bb_empty_ebitmap(&b); /* policycaps */
    bb_empty_ebitmap(&b); /* permissive_map */

    /* sym 0: commons (0) */
    bb_u32(&b, 0); bb_u32(&b, 0);

    /* sym 1: classes (4 classes: 1=process, 2=file, 3=dir, 4=security) */
    bb_u32(&b, 4); bb_u32(&b, 4);
    const char *proc_p[] = {"transition", "dyntransition", "setcurrent", "fork", "setexec"};
    bb_class(&b, "process", 1, proc_p, 5);
    const char *file_p[] = {"read", "write", "open", "getattr", "entrypoint", "execute"};
    bb_class(&b, "file", 2, file_p, 6);
    const char *dir_p[] = {"read", "write", "open", "search", "add_name", "getattr"};
    bb_class(&b, "dir", 3, dir_p, 6);
    const char *sec_p[] = {"setenforce", "load_policy", "check_context"};
    bb_class(&b, "security", 4, sec_p, 3);

    /* sym 2: roles (2: 1=object_r, 2=r) */
    bb_u32(&b, 2); bb_u32(&b, 2);
    bb_u32(&b, 8); bb_u32(&b, 1); bb_u32(&b, 0); bb_push(&b, "object_r", 8);
    bb_empty_ebitmap(&b); bb_empty_ebitmap(&b);
    bb_u32(&b, 1); bb_u32(&b, 2); bb_u32(&b, 0); bb_push(&b, "r", 1);
    bb_empty_ebitmap(&b); bb_empty_ebitmap(&b);

    /* sym 3: types (5: 1=kernel, 2=dom_t, 3=allowed_t, 4=denied_t, 5=unlabeled) */
    const char *types[] = {"kernel", "dom_t", "allowed_t", "denied_t", "unlabeled"};
    bb_u32(&b, 5); bb_u32(&b, 5);
    for (uint32_t i = 0; i < 5; i++) {
        bb_u32(&b, (uint32_t)strlen(types[i]));
        bb_u32(&b, i + 1);
        bb_u32(&b, 1); /* primary = 1 */
        bb_u32(&b, 0); /* props = 0 (not attr/alias) */
        bb_push(&b, types[i], strlen(types[i]));
    }

    /* sym 4: users (1: u) */
    bb_u32(&b, 1); bb_u32(&b, 1);
    bb_u32(&b, 1); bb_u32(&b, 1); bb_u32(&b, 0); bb_push(&b, "u", 1);
    bb_empty_ebitmap(&b);
    bb_u32(&b, 1); bb_u32(&b, 1); bb_empty_ebitmap(&b);
    bb_u32(&b, 1); bb_empty_ebitmap(&b);

    /* sym 5: bools (0) */
    bb_u32(&b, 0); bb_u32(&b, 0);
    /* sym 6: levels (1: s0 -> 1) */
    bb_u32(&b, 1); bb_u32(&b, 1);
    bb_u32(&b, 2); bb_u32(&b, 0); bb_push(&b, "s0", 2);
    bb_u32(&b, 1); bb_empty_ebitmap(&b);
    /* sym 7: cats (0) */
    bb_u32(&b, 0); bb_u32(&b, 0);

    /* avtab ALLOW (0x0001) entries:
     * NOTE: no rule for (dom_t=2, denied_t=4, file=2) -> MUST deny!
     * Also no rule for (kernel=1, denied_t=4, file=2) so dom_t opening denied_t is denied too.
     */
    struct { uint16_t s, t, c, spec; uint32_t mask; } rules[] = {
        {1, 1, 1, 0x0001, 0x1f}, /* kernel -> kernel process (incl. setcurrent, setexec) */
        {1, 2, 1, 0x0001, 0x01}, /* kernel -> dom_t process: transition only, NO dyntransition */
        {1, 1, 2, 0x0001, 0x0f}, /* kernel -> kernel file */
        {1, 1, 3, 0x0001, 0x3f}, /* kernel -> kernel dir */
        {1, 1, 4, 0x0001, 0x07}, /* kernel -> kernel security */
        {1, 5, 2, 0x0001, 0x0f}, /* kernel -> unlabeled file */
        {1, 5, 3, 0x0001, 0x3f}, /* kernel -> unlabeled dir */
        {1, 3, 2, 0x0001, 0x0f}, /* kernel -> allowed_t file */
        {2, 2, 1, 0x0001, 0x0f}, /* dom_t -> dom_t process */
        {2, 3, 2, 0x0001, (1U << 0) | (1U << 2) | (1U << 3) | (1U << 4)}, /* dom_t -> allowed_t file: read|open|getattr|entrypoint */
        {2, 5, 2, 0x0001, 0x0f}, /* dom_t -> unlabeled file */
        {2, 5, 3, 0x0001, 0x3f}, /* dom_t -> unlabeled dir */
    };
    uint32_t nrules = (uint32_t)(sizeof(rules) / sizeof(rules[0]));
    bb_u32(&b, nrules);
    for (uint32_t i = 0; i < nrules; i++) {
        bb_u16(&b, rules[i].s);
        bb_u16(&b, rules[i].t);
        bb_u16(&b, rules[i].c);
        bb_u16(&b, rules[i].spec);
        bb_u32(&b, rules[i].mask);
    }

    /* cond_list (0), role_trans (0), role_allow (0), filename_trans (0) */
    bb_u32(&b, 0); bb_u32(&b, 0); bb_u32(&b, 0); bb_u32(&b, 0);
    /* ocontexts (7 empty) */
    for (int i = 0; i < 7; i++) bb_u32(&b, 0);
    /* genfs (0) */
    bb_u32(&b, 0);
    /* range_trans (0) */
    bb_u32(&b, 0);
    /* type_attr_map (5 empty ebitmaps) */
    for (int i = 0; i < 5; i++) bb_empty_ebitmap(&b);

    *out_buf = b.p;
    return b.len;
}

/* Case 1: SELinux binary policydb parser + fail-closed enforcing */
static void test_a61_selinux_binary_policydb(void) {
    mkdir("/sys", 0755);
    mkdir("/sys/fs", 0755);
    mkdir("/sys/fs/selinux", 0755);
    (void)mount("selinuxfs", "/sys/fs/selinux", "selinuxfs", 0, NULL);

    uint8_t *pol = NULL;
    size_t plen = build_test_policydb_v30(&pol);
    int fd = open("/sys/fs/selinux/load", O_WRONLY);
    if (fd < 0) {
        free(pol);
        report_case("a61_selinux_binary_policydb", 0, "open /sys/fs/selinux/load failed");
        return;
    }
    ssize_t wn = write(fd, pol, plen);
    int werr = errno;
    close(fd);
    free(pol);
    if (wn != (ssize_t)plen) {
        char d[128];
        snprintf(d, sizeof(d), "write load failed wn=%zd err=%d", wn, werr);
        report_case("a61_selinux_binary_policydb", 0, d);
        return;
    }

    char buf[256] = {0};
    int rlen = read_str_file("/sys/fs/selinux/class/file/perms/read", buf, sizeof(buf));
    if (rlen <= 0 || strtoul(buf, NULL, 0) == 0) {
        report_case("a61_selinux_binary_policydb", 0, "class/file/perms/read mismatch");
        return;
    }
    int deny_unk = -1;
    if (read_str_file("/sys/fs/selinux/deny_unknown", buf, sizeof(buf)) > 0) {
        deny_unk = atoi(buf);
    }

    /* Create labeled files and test live enforce=1 VFS open enforcement in child */
    const char *p_allow = "/tmp/m4_se_allow";
    const char *p_deny = "/tmp/m4_se_deny";
    int fa = open(p_allow, O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fa >= 0) close(fa);
    int fdn = open(p_deny, O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fdn >= 0) close(fdn);
    const char *lbl_a = "u:object_r:allowed_t:s0";
    const char *lbl_d = "u:object_r:denied_t:s0";
    int x1 = setxattr(p_allow, "security.selinux", lbl_a, strlen(lbl_a) + 1, 0);
    int x2 = setxattr(p_deny, "security.selinux", lbl_d, strlen(lbl_d) + 1, 0);

    int pfd_go[2], pfd_res[2];
    pipe(pfd_go);
    pipe(pfd_res);
    pid_t pid = fork();
    if (pid == 0) {
        close(pfd_go[1]);
        close(pfd_res[0]);
        const char *dom = "u:r:dom_t:s0";
        (void)write_str_file("/proc/self/attr/current", dom);
        char ch = 0;
        read(pfd_go[0], &ch, 1);
        int r_allow = open(p_allow, O_RDONLY);
        int e_allow = (r_allow >= 0) ? 0 : errno;
        if (r_allow >= 0) close(r_allow);
        int r_deny = open(p_deny, O_RDONLY);
        int e_deny = (r_deny >= 0) ? 0 : errno;
        if (r_deny >= 0) close(r_deny);
        int res[2] = { e_allow, e_deny };
        write(pfd_res[1], res, sizeof(res));
        _exit(0);
    }
    close(pfd_go[0]);
    close(pfd_res[1]);
    usleep(20000);
    (void)write_str_file("/sys/fs/selinux/enforce", "1\n");

    /* Check /sys/fs/selinux/access while enforcing (class 2 = file) */
    int afd = open("/sys/fs/selinux/access", O_RDWR);
    uint32_t allow_mask = 0, deny_mask = 0xdeadbeefU;
    if (afd >= 0) {
        const char *q1 = "u:r:dom_t:s0 u:object_r:allowed_t:s0 2";
        (void)write(afd, q1, strlen(q1));
        lseek(afd, 0, SEEK_SET);
        memset(buf, 0, sizeof(buf));
        if (read(afd, buf, sizeof(buf) - 1) > 0) {
            allow_mask = (uint32_t)strtoul(buf, NULL, 16);
        }
        close(afd);
    }
    afd = open("/sys/fs/selinux/access", O_RDWR);
    if (afd >= 0) {
        const char *q2 = "u:r:dom_t:s0 u:object_r:denied_t:s0 2";
        (void)write(afd, q2, strlen(q2));
        lseek(afd, 0, SEEK_SET);
        memset(buf, 0, sizeof(buf));
        if (read(afd, buf, sizeof(buf) - 1) > 0) {
            deny_mask = (uint32_t)strtoul(buf, NULL, 16);
        }
        close(afd);
    }

    write(pfd_go[1], "1", 1);
    int res[2] = { -1, -1 };
    read(pfd_res[0], res, sizeof(res));
    close(pfd_go[1]);
    close(pfd_res[0]);
    int st = 0;
    waitpid(pid, &st, 0);
    (void)write_str_file("/sys/fs/selinux/enforce", "0\n");
    unlink(p_allow);
    unlink(p_deny);

    int ok = (deny_unk == 1)
        && ((allow_mask & 0x5U) == 0x5U)
        && (deny_mask == 0U)
        && (x1 == 0 && x2 == 0)
        && (res[0] == 0)
        && (res[1] == EACCES);
    char det[192];
    snprintf(det, sizeof(det),
             "deny_unk=%d allow_mask=0x%x deny_mask=0x%x x=%d/%d open_allow_err=%d open_deny_err=%d",
             deny_unk, allow_mask, deny_mask, x1, x2, res[0], res[1]);
    report_case("a61_selinux_binary_policydb", ok, det);
}

/* ---------- Case 1b: process label changes are checked against the policy ----------
 * Linux selinux_setprocattr() / selinux_bprm_creds_for_exec(): with a policy
 * loaded, euid 0 does not bypass process:setcurrent/dyntransition, and an
 * attr/exec domain change needs process:transition plus file:entrypoint.
 * Permissive mode computes the same decision and logs "avc: denied ...
 * permissive=1" without denying. Uses the a61 policy (still loaded):
 * kernel->kernel process has setcurrent|setexec; kernel->dom_t has only
 * transition; dom_t->allowed_t file has entrypoint, dom_t->denied_t has none. */
static const char *g_self = "/proc/self/exe";

static int copy_file(const char *src, const char *dst) {
    int in = open(src, O_RDONLY);
    if (in < 0) return -1;
    int out = open(dst, O_CREAT | O_WRONLY | O_TRUNC, 0755);
    if (out < 0) { close(in); return -1; }
    char buf[65536];
    ssize_t n;
    int rc = 0;
    while ((n = read(in, buf, sizeof(buf))) > 0) {
        if (write(out, buf, (size_t)n) != n) { rc = -1; break; }
    }
    if (n < 0) rc = -1;
    close(in);
    close(out);
    return rc;
}

/* Run one step in a child as root in domain kernel: `prep` runs permissive,
 * then the parent sets enforce=`enf` and the child runs `act`. Returns the
 * child's reported errno (0 = success), or -2 when an exec succeeded and the
 * new image exited 0. */
enum { ACT_SETCUR_DOM, ACT_SETCUR_SAME, ACT_EXEC_OK, ACT_EXEC_DENIED_EP, ACT_EXEC_NO_TRANS };
static int procattr_step(int act, int enf) {
    int go[2], res[2], rdy[2];
    if (pipe(go) || pipe2(res, O_CLOEXEC) || pipe(rdy)) return -100;
    pid_t pid = fork();
    if (pid == 0) {
        close(go[1]); close(res[0]); close(rdy[0]);
        int afd = open("/proc/self/attr/current", O_WRONLY);
        int efd = open("/proc/self/attr/exec", O_WRONLY);
        const char *exec_path = NULL;
        if (act == ACT_EXEC_OK || act == ACT_EXEC_DENIED_EP) {
            const char *d = "u:r:dom_t:s0";
            if (efd < 0 || write(efd, d, strlen(d)) != (ssize_t)strlen(d)) _exit(90);
            exec_path = act == ACT_EXEC_OK ? "/tmp/m4_ep_ok" : "/tmp/m4_ep_bad";
        } else if (act == ACT_EXEC_NO_TRANS) {
            /* kernel -> denied_t: no transition permission at all */
            const char *d = "u:r:denied_t:s0";
            if (efd < 0 || write(efd, d, strlen(d)) != (ssize_t)strlen(d)) _exit(91);
            exec_path = "/tmp/m4_ep_ok";
        }
        char c = 'r';
        (void)write(rdy[1], &c, 1);
        (void)read(go[0], &c, 1);
        int err = 0;
        if (act == ACT_SETCUR_DOM || act == ACT_SETCUR_SAME) {
            const char *v = act == ACT_SETCUR_DOM ? "u:r:dom_t:s0" : "u:r:kernel:s0";
            if (afd < 0) err = 999;
            else if (write(afd, v, strlen(v)) < 0) err = errno;
        } else {
            char *av[] = { (char *)exec_path, (char *)"--m4-exit0", NULL };
            char *ev[] = { NULL };
            execve(exec_path, av, ev);
            err = errno;
        }
        (void)write(res[1], &err, sizeof(err));
        _exit(err ? 1 : 0);
    }
    close(go[0]); close(res[1]); close(rdy[1]);
    char c = 0;
    (void)read(rdy[0], &c, 1);
    if (enf) (void)write_str_file("/sys/fs/selinux/enforce", "1\n");
    (void)write(go[1], "g", 1);
    int err = -1;
    ssize_t n = read(res[0], &err, sizeof(err));
    int st = 0;
    waitpid(pid, &st, 0);
    if (enf) (void)write_str_file("/sys/fs/selinux/enforce", "0\n");
    close(go[1]); close(res[0]); close(rdy[0]);
    if (n == 0) return (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? -2 : -3;
    return n == (ssize_t)sizeof(err) ? err : -4;
}

static int kmsg_has(const char *a, const char *b) {
    int fd = open("/dev/kmsg", O_RDONLY | O_NONBLOCK);
    if (fd < 0) return 0;
    char rec[8192];
    int found = 0;
    for (int i = 0; i < 100000; i++) {
        ssize_t n = read(fd, rec, sizeof(rec) - 1);
        if (n < 0) {
            if (errno == EPIPE) continue;
            break;
        }
        rec[n] = 0;
        if (strstr(rec, a) && strstr(rec, b)) { found = 1; break; }
    }
    close(fd);
    return found;
}

static void test_a61_selinux_procattr_policy(void) {
    char ldet[96] = {0};
    int lab_ok = copy_file(g_self, "/tmp/m4_ep_ok") == 0
        && copy_file(g_self, "/tmp/m4_ep_bad") == 0;
    const char *la = "u:object_r:allowed_t:s0";
    const char *ld = "u:object_r:denied_t:s0";
    lab_ok = lab_ok
        && setxattr("/tmp/m4_ep_ok", "security.selinux", la, strlen(la) + 1, 0) == 0
        && setxattr("/tmp/m4_ep_bad", "security.selinux", ld, strlen(ld) + 1, 0) == 0;
    snprintf(ldet, sizeof(ldet), "label_ok=%d", lab_ok);

    int e_dom = procattr_step(ACT_SETCUR_DOM, 1);     /* root, no dyntransition: EACCES */
    int e_same = procattr_step(ACT_SETCUR_SAME, 1);   /* setcurrent to itself: allowed */
    int e_exok = procattr_step(ACT_EXEC_OK, 1);       /* transition + entrypoint: exec runs */
    int e_exep = procattr_step(ACT_EXEC_DENIED_EP, 1);/* no entrypoint on denied_t: EACCES */
    int e_exnt = procattr_step(ACT_EXEC_NO_TRANS, 1); /* no kernel->denied_t transition: EACCES */
    int e_perm = procattr_step(ACT_SETCUR_DOM, 0);    /* permissive: allowed but logged */
    int logged = kmsg_has("dyntransition", "permissive=1");
    unlink("/tmp/m4_ep_ok");
    unlink("/tmp/m4_ep_bad");

    int ok = lab_ok && e_dom == EACCES && e_same == 0 && e_exok == -2
        && e_exep == EACCES && e_exnt == EACCES && e_perm == 0 && logged;
    char det[256];
    snprintf(det, sizeof(det),
             "%s setcur_dom=%d setcur_same=%d exec_ok=%d exec_no_entrypoint=%d exec_no_transition=%d "
             "permissive_setcur=%d avc_logged=%d",
             ldet, e_dom, e_same, e_exok, e_exep, e_exnt, e_perm, logged);
    report_case("a61_selinux_procattr_policy", ok, det);
}

/* ---------- Case 2: iptables / xtables packet evaluation & counters ---------- */
static void put_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xff);
    p[1] = (uint8_t)((v >> 8) & 0xff);
}
static void put_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xff);
    p[1] = (uint8_t)((v >> 8) & 0xff);
    p[2] = (uint8_t)((v >> 16) & 0xff);
    p[3] = (uint8_t)((v >> 24) & 0xff);
}
static uint64_t get_u64_le(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 7; i >= 0; i--) v = (v << 8) | p[i];
    return v;
}

static int udp_probe_once(uint16_t port) {
    int rx = socket(AF_INET, SOCK_DGRAM, 0);
    int tx = socket(AF_INET, SOCK_DGRAM, 0);
    if (rx < 0 || tx < 0) {
        if (rx >= 0) close(rx);
        if (tx >= 0) close(tx);
        return -1;
    }
    struct sockaddr_in addr = {0};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons(port);
    int on = 1;
    setsockopt(rx, SOL_SOCKET, SO_REUSEADDR, &on, sizeof(on));
    if (bind(rx, (struct sockaddr *)&addr, sizeof(addr)) != 0) {
        close(rx);
        close(tx);
        return -1;
    }
    const char *msg = "m4xt";
    sendto(tx, msg, 4, 0, (struct sockaddr *)&addr, sizeof(addr));
    struct pollfd pfd = { .fd = rx, .events = POLLIN };
    int pr = poll(&pfd, 1, 80);
    char rbuf[16];
    int got = 0;
    if (pr > 0 && (pfd.revents & POLLIN)) {
        ssize_t n = recv(rx, rbuf, sizeof(rbuf), MSG_DONTWAIT);
        if (n == 4) got = 1;
    }
    close(rx);
    close(tx);
    return got;
}

static void write_std_entry(uint8_t *base, uint16_t proto, uint32_t match_len, int32_t verdict) {
    memset(base, 0, IPT_ENTRY_HDR_LEN + match_len + XT_STD_TARGET_LEN);
    put_u16_le(base + 80, proto);
    put_u16_le(base + 88, (uint16_t)(IPT_ENTRY_HDR_LEN + match_len)); /* target_offset */
    put_u16_le(base + 90, (uint16_t)(IPT_ENTRY_HDR_LEN + match_len + XT_STD_TARGET_LEN)); /* next_offset */
    uint8_t *tgt = base + IPT_ENTRY_HDR_LEN + match_len;
    put_u16_le(tgt, XT_STD_TARGET_LEN);
    /* name = "" (standard target), revision = 0 */
    put_u32_le(tgt + 32, (uint32_t)verdict);
}

static void write_err_entry(uint8_t *base) {
    memset(base, 0, IPT_ENTRY_HDR_LEN + XT_ERR_TARGET_LEN);
    put_u16_le(base + 88, IPT_ENTRY_HDR_LEN);
    put_u16_le(base + 90, IPT_ENTRY_HDR_LEN + XT_ERR_TARGET_LEN);
    uint8_t *tgt = base + IPT_ENTRY_HDR_LEN;
    put_u16_le(tgt, XT_ERR_TARGET_LEN);
    memcpy(tgt + 2, "ERROR", 5);
}

static void test_a62_iptables_packet_filtering(void) {
    int rs = socket(AF_INET, SOCK_RAW, IPPROTO_RAW);
    if (rs < 0) {
        report_case("a62_iptables_packet_filtering", 0, "SOCK_RAW failed");
        return;
    }

    uint8_t info[84] = {0};
    memcpy(info, "filter", 6);
    socklen_t ilen = sizeof(info);
    if (getsockopt(rs, IPPROTO_IP, IPT_SO_GET_INFO, info, &ilen) != 0) {
        close(rs);
        report_case("a62_iptables_packet_filtering", 0, "IPT_SO_GET_INFO failed");
        return;
    }
    uint32_t orig_n = (uint32_t)info[76] | ((uint32_t)info[77] << 8) | ((uint32_t)info[78] << 16) | ((uint32_t)info[79] << 24);
    uint32_t orig_sz = (uint32_t)info[80] | ((uint32_t)info[81] << 8) | ((uint32_t)info[82] << 16) | ((uint32_t)info[83] << 24);
    uint8_t *orig_blob = calloc(1, 40 + orig_sz);
    memcpy(orig_blob, "filter", 6);
    put_u32_le(orig_blob + 32, orig_sz);
    socklen_t elen = 40 + orig_sz;
    int got_orig = (getsockopt(rs, IPPROTO_IP, IPT_SO_GET_ENTRIES, orig_blob, &elen) == 0);

    /* Build replacement filter table:
     * Hook 1 (LOCAL_IN):
     *   entry 0 (200B @0): proto=UDP, match "udp" dport=18421 -> NF_DROP (-1)
     *   entry 1 (152B @200): underflow LOCAL_IN -> NF_ACCEPT (-2)
     * Hook 2 (FORWARD): entry 2 (152B @352) -> NF_ACCEPT (-2)
     * Hook 3 (LOCAL_OUT): entry 3 (152B @504) -> NF_ACCEPT (-2)
     * End ERROR: entry 4 (176B @656)
     * Total entries size = 832
     */
    const uint16_t drop_port = 18421;
    const uint32_t m_sz = 48;
    const uint32_t e0_sz = IPT_ENTRY_HDR_LEN + m_sz + XT_STD_TARGET_LEN; /* 200 */
    const uint32_t std_sz = IPT_ENTRY_HDR_LEN + XT_STD_TARGET_LEN;       /* 152 */
    const uint32_t err_sz = IPT_ENTRY_HDR_LEN + XT_ERR_TARGET_LEN;       /* 176 */
    const uint32_t esz = e0_sz + 3 * std_sz + err_sz;                    /* 832 */
    uint8_t *rep = calloc(1, 96 + esz);
    memcpy(rep, "filter", 6);
    put_u32_le(rep + 32, 0x0e); /* valid_hooks */
    put_u32_le(rep + 36, 5);    /* num_entries */
    put_u32_le(rep + 40, esz);
    put_u32_le(rep + 44 + 1 * 4, 0);
    put_u32_le(rep + 44 + 2 * 4, e0_sz + std_sz);
    put_u32_le(rep + 44 + 3 * 4, e0_sz + 2 * std_sz);
    put_u32_le(rep + 64 + 1 * 4, e0_sz);
    put_u32_le(rep + 64 + 2 * 4, e0_sz + std_sz);
    put_u32_le(rep + 64 + 3 * 4, e0_sz + 2 * std_sz);

    uint8_t *ents = rep + 96;
    write_std_entry(ents, IPPROTO_UDP, m_sz, -1 /* NF_DROP */);
    put_u16_le(ents + IPT_ENTRY_HDR_LEN, m_sz);
    memcpy(ents + IPT_ENTRY_HDR_LEN + 2, "udp", 3);
    uint8_t *udata = ents + IPT_ENTRY_HDR_LEN + 32;
    put_u16_le(udata + 0, 0);
    put_u16_le(udata + 2, 65535);
    put_u16_le(udata + 4, drop_port);
    put_u16_le(udata + 6, drop_port);
    write_std_entry(ents + e0_sz, 0, 0, -2 /* NF_ACCEPT */);
    write_std_entry(ents + e0_sz + std_sz, 0, 0, -2);
    write_std_entry(ents + e0_sz + 2 * std_sz, 0, 0, -2);
    write_err_entry(ents + e0_sz + 3 * std_sz);

    int set_rc = setsockopt(rs, IPPROTO_IP, IPT_SO_SET_REPLACE, rep, 96 + esz);
    int r_drop = udp_probe_once(drop_port);
    int r_pass = udp_probe_once(drop_port + 1);

    /* Read counters back */
    uint64_t pcnt = 0, bcnt = 0;
    uint8_t *cur_blob = calloc(1, 40 + esz);
    memcpy(cur_blob, "filter", 6);
    put_u32_le(cur_blob + 32, esz);
    socklen_t clen = 40 + esz;
    if (getsockopt(rs, IPPROTO_IP, IPT_SO_GET_ENTRIES, cur_blob, &clen) == 0) {
        pcnt = get_u64_le(cur_blob + 40 + 96);
        bcnt = get_u64_le(cur_blob + 40 + 104);
    }
    free(cur_blob);

    /* Unsupported match must fail closed */
    memcpy(ents + IPT_ENTRY_HDR_LEN + 2, "bogus_ext\0", 10);
    int bad_rc = setsockopt(rs, IPPROTO_IP, IPT_SO_SET_REPLACE, rep, 96 + esz);
    int bad_err = errno;
    free(rep);

    /* Restore original table */
    int rest_rc = -1;
    if (got_orig) {
        uint8_t *rest = calloc(1, 96 + orig_sz);
        memcpy(rest, "filter", 6);
        put_u32_le(rest + 32, 0x0e);
        put_u32_le(rest + 36, orig_n);
        put_u32_le(rest + 40, orig_sz);
        memcpy(rest + 44, info + 36, 20);
        memcpy(rest + 64, info + 56, 20);
        memcpy(rest + 96, orig_blob + 40, orig_sz);
        rest_rc = setsockopt(rs, IPPROTO_IP, IPT_SO_SET_REPLACE, rest, 96 + orig_sz);
        free(rest);
    }
    free(orig_blob);
    close(rs);

    int r_after = udp_probe_once(drop_port);
    int ok = (set_rc == 0) && (r_drop == 0) && (r_pass == 1)
        && (pcnt >= 1 && bcnt > 0)
        && (bad_rc < 0 && (bad_err == EOPNOTSUPP || bad_err == ENOENT || bad_err == EINVAL))
        && (rest_rc == 0) && (r_after == 1);
    char det[192];
    snprintf(det, sizeof(det),
             "set=%d drop=%d pass=%d pcnt=%llu bcnt=%llu bad_err=%d rest=%d after=%d",
             set_rc, r_drop, r_pass, (unsigned long long)pcnt, (unsigned long long)bcnt,
             bad_err, rest_rc, r_after);
    report_case("a62_iptables_packet_filtering", ok, det);
}

/* ---------- Case 3: fail-closed stubs ---------- */
static void test_a62_fail_closed_stubs(void) {
    /* 1. NETLINK_NETFILTER -> NLMSG_ERROR -EOPNOTSUPP */
    int nf_err = 0;
    int nl = socket(AF_NETLINK, SOCK_RAW, NETLINK_NETFILTER);
    if (nl >= 0) {
        struct nlmsghdr hdr = {
            .nlmsg_len = sizeof(struct nlmsghdr),
            .nlmsg_type = 0x0100,
            .nlmsg_flags = NLM_F_REQUEST | NLM_F_ACK,
            .nlmsg_seq = 1,
            .nlmsg_pid = 0,
        };
        if (send(nl, &hdr, sizeof(hdr), 0) >= 0) {
            uint8_t rbuf[256] = {0};
            ssize_t rn = recv(nl, rbuf, sizeof(rbuf), 0);
            if (rn >= (ssize_t)(sizeof(struct nlmsghdr) + sizeof(struct nlmsgerr))) {
                struct nlmsghdr *rh = (struct nlmsghdr *)rbuf;
                if (rh->nlmsg_type == NLMSG_ERROR) {
                    struct nlmsgerr *er = (struct nlmsgerr *)(rbuf + sizeof(struct nlmsghdr));
                    nf_err = -er->error;
                }
            }
        }
        close(nl);
    }

    /* 2. init_module / finit_module / delete_module: root -> ENOSYS, unpriv -> EPERM */
    uint8_t dummy[16] = {0};
    long mr1 = syscall(__NR_init_module, dummy, sizeof(dummy), "");
    int me1 = errno;
    long mr2 = syscall(__NR_delete_module, "bogus", 0);
    int me2 = errno;
    int unpriv_err = 0;
    pid_t pid = fork();
    if (pid == 0) {
        if (setgid(1000) == 0 && setuid(1000) == 0) {
            (void)syscall(__NR_init_module, dummy, sizeof(dummy), "");
            _exit(errno);
        }
        _exit(250);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    if (WIFEXITED(st)) unpriv_err = WEXITSTATUS(st);

    /* 3. tracefs kprobe_events / uprobe_events / dynamic_events -> EOPNOTSUPP */
    mkdir("/sys/kernel", 0755);
    mkdir("/sys/kernel/tracing", 0755);
    (void)mount("tracefs", "/sys/kernel/tracing", "tracefs", 0, NULL);
    int ke = -write_str_file("/sys/kernel/tracing/kprobe_events", "p:m4probe do_sys_open\n");
    int ue = -write_str_file("/sys/kernel/tracing/uprobe_events", "p:m4uprobe /bin/sh:0x100\n");
    int de = -write_str_file("/sys/kernel/tracing/dynamic_events", "p:m4dyn do_sys_open\n");

    /* 4. BPF_PROG_TYPE_KPROBE load ok, BPF_LINK_CREATE attach EOPNOTSUPP */
    struct bpf_insn insns[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, BPF_REG_0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    union bpf_attr pattr;
    memset(&pattr, 0, sizeof(pattr));
    pattr.prog_type = BPF_PROG_TYPE_KPROBE;
    pattr.insn_cnt = 2;
    pattr.insns = (uint64_t)(uintptr_t)insns;
    pattr.license = (uint64_t)(uintptr_t)"GPL";
    int kprog = (int)syscall(__NR_bpf, BPF_PROG_LOAD, &pattr, sizeof(pattr));
    int link_err = 0;
    if (kprog >= 0) {
        union bpf_attr lattr;
        memset(&lattr, 0, sizeof(lattr));
        lattr.link_create.prog_fd = kprog;
        lattr.link_create.target_fd = 0;
        lattr.link_create.attach_type = BPF_PERF_EVENT;
        if (syscall(__NR_bpf, BPF_LINK_CREATE, &lattr, sizeof(lattr)) < 0) {
            link_err = errno;
        }
        close(kprog);
    }

    int ok = (nf_err == EOPNOTSUPP)
        && (mr1 < 0 && me1 == ENOSYS) && (mr2 < 0 && me2 == ENOSYS) && (unpriv_err == EPERM)
        && (ke == EOPNOTSUPP && ue == EOPNOTSUPP && de == EOPNOTSUPP)
        && (kprog >= 0 && link_err == EOPNOTSUPP);
    char det[192];
    snprintf(det, sizeof(det),
             "nf=%d mod=%d/%d unpriv=%d trace=%d/%d/%d kprog=%d link=%d",
             nf_err, me1, me2, unpriv_err, ke, ue, de, kprog, link_err);
    report_case("a62_fail_closed_stubs", ok, det);
}

/* ---------- Case 4: cgroup BPF_CGROUP_DEVICE on open & mknodat ---------- */
static void test_a63_cgroup_device_bpf(void) {
    mkdir("/sys/fs/cgroup", 0755);
    (void)mount("cgroup2", "/sys/fs/cgroup", "cgroup2", 0, NULL);
    mkdir("/sys/fs/cgroup/m4_dev", 0755);

    /* Deny major==1 && minor==5 (/dev/zero), allow everything else */
    struct bpf_insn insns[] = {
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, BPF_REG_2, BPF_REG_1, 4, 0),
        INSN_RAW(BPF_JMP | BPF_JNE | BPF_K, BPF_REG_2, 0, 4, 1),
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, BPF_REG_3, BPF_REG_1, 8, 0),
        INSN_RAW(BPF_JMP | BPF_JNE | BPF_K, BPF_REG_3, 0, 2, 5),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, BPF_REG_0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, BPF_REG_0, 0, 0, 1),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    union bpf_attr pattr;
    memset(&pattr, 0, sizeof(pattr));
    pattr.prog_type = BPF_PROG_TYPE_CGROUP_DEVICE;
    pattr.expected_attach_type = BPF_CGROUP_DEVICE;
    pattr.insn_cnt = 8;
    pattr.insns = (uint64_t)(uintptr_t)insns;
    pattr.license = (uint64_t)(uintptr_t)"GPL";
    int pfd = (int)syscall(__NR_bpf, BPF_PROG_LOAD, &pattr, sizeof(pattr));
    int cgfd = open("/sys/fs/cgroup/m4_dev", O_RDONLY | O_DIRECTORY);
    int att_rc = -1;
    if (pfd >= 0 && cgfd >= 0) {
        union bpf_attr aattr;
        memset(&aattr, 0, sizeof(aattr));
        aattr.target_fd = cgfd;
        aattr.attach_bpf_fd = pfd;
        aattr.attach_type = BPF_CGROUP_DEVICE;
        att_rc = (int)syscall(__NR_bpf, BPF_PROG_ATTACH, &aattr, sizeof(aattr));
    }

    int go[2], done[2];
    pipe(go);
    pipe(done);
    pid_t pid = fork();
    if (pid == 0) {
        close(go[1]);
        close(done[0]);
        char c = 0;
        read(go[0], &c, 1);
        int r_zero = open("/dev/zero", O_RDONLY);
        int e_zero = (r_zero >= 0) ? 0 : errno;
        if (r_zero >= 0) close(r_zero);
        unlink("/tmp/m4_dev_zero_nod");
        int r_mk = (int)syscall(__NR_mknodat, AT_FDCWD, "/tmp/m4_dev_zero_nod", S_IFCHR | 0666, makedev(1, 5));
        int e_mk = (r_mk == 0) ? 0 : errno;
        unlink("/tmp/m4_dev_zero_nod");
        int r_null = open("/dev/null", O_RDONLY);
        int e_null = (r_null >= 0) ? 0 : errno;
        if (r_null >= 0) close(r_null);
        int out[3] = { e_zero, e_mk, e_null };
        write(done[1], out, sizeof(out));
        _exit(0);
    }
    close(go[0]);
    close(done[1]);
    char pbuf[32];
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)pid);
    int move_err = write_str_file("/sys/fs/cgroup/m4_dev/cgroup.procs", pbuf);
    write(go[1], "1", 1);
    int out[3] = { -1, -1, -1 };
    read(done[0], out, sizeof(out));
    close(go[1]);
    close(done[0]);
    waitpid(pid, NULL, 0);

    if (pfd >= 0 && cgfd >= 0 && att_rc == 0) {
        union bpf_attr dattr;
        memset(&dattr, 0, sizeof(dattr));
        dattr.target_fd = cgfd;
        dattr.attach_bpf_fd = pfd;
        dattr.attach_type = BPF_CGROUP_DEVICE;
        syscall(__NR_bpf, BPF_PROG_DETACH, &dattr, sizeof(dattr));
    }
    if (cgfd >= 0) close(cgfd);
    if (pfd >= 0) close(pfd);

    int ok = (pfd >= 0 && att_rc == 0 && move_err == 0 && out[0] == EPERM && out[1] == EPERM && out[2] == 0);
    char det[160];
    snprintf(det, sizeof(det), "pfd=%d att=%d move=%d zero=%d mknod=%d null=%d",
             pfd, att_rc, move_err, out[0], out[1], out[2]);
    report_case("a63_cgroup_device_bpf", ok, det);
}

/* ---------- Case 5: cpu.max throttling & cpu.weight EEVDF shares ---------- */
static void spin_for_wall_ms(uint64_t wall_ms) {
    uint64_t end = now_ns(CLOCK_MONOTONIC) + wall_ms * 1000000ULL;
    volatile uint64_t sink = 0;
    while (now_ns(CLOCK_MONOTONIC) < end) {
        for (int i = 0; i < 200; i++) sink += (uint64_t)i;
    }
    (void)sink;
}

static void test_a63_cgroup_cpu_weight_and_max(void) {
    mkdir("/sys/fs/cgroup/m4_cmax", 0755);
    int e_cmax = write_str_file("/sys/fs/cgroup/m4_cmax/cpu.max", "20000 100000\n");

    int p_go[2], p_res[2];
    pipe(p_go);
    pipe(p_res);
    pid_t cp = fork();
    if (cp == 0) {
        close(p_go[1]);
        close(p_res[0]);
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(1, &set);
        sched_setaffinity(0, sizeof(set), &set);
        char ch = 0;
        read(p_go[0], &ch, 1);
        uint64_t c0 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        spin_for_wall_ms(320);
        uint64_t c1 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        uint64_t cpu_ms = (c1 - c0) / 1000000ULL;
        write(p_res[1], &cpu_ms, sizeof(cpu_ms));
        _exit(0);
    }
    close(p_go[0]);
    close(p_res[1]);
    char pbuf[32];
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)cp);
    write_str_file("/sys/fs/cgroup/m4_cmax/cgroup.procs", pbuf);
    write(p_go[1], "1", 1);
    uint64_t cmax_cpu_ms = 9999;
    read(p_res[0], &cmax_cpu_ms, sizeof(cmax_cpu_ms));
    close(p_go[1]);
    close(p_res[0]);
    waitpid(cp, NULL, 0);

    char stat_buf[512] = {0};
    read_str_file("/sys/fs/cgroup/m4_cmax/cpu.stat", stat_buf, sizeof(stat_buf));
    uint64_t nr_throt = 0, throt_usec = 0;
    const char *p1 = strstr(stat_buf, "nr_throttled ");
    if (p1) nr_throt = strtoull(p1 + 13, NULL, 10);
    const char *p2 = strstr(stat_buf, "throttled_usec ");
    if (p2) throt_usec = strtoull(p2 + 15, NULL, 10);

    /* cpu.weight: 400 vs 100 contending on CPU 1 for 400ms */
    mkdir("/sys/fs/cgroup/m4_whi", 0755);
    mkdir("/sys/fs/cgroup/m4_wlo", 0755);
    write_str_file("/sys/fs/cgroup/m4_whi/cpu.weight", "400\n");
    write_str_file("/sys/fs/cgroup/m4_wlo/cpu.weight", "100\n");

    int go_w[2], res_hi[2], res_lo[2];
    pipe(go_w);
    pipe(res_hi);
    pipe(res_lo);
    pid_t p_hi = fork();
    if (p_hi == 0) {
        close(go_w[1]); close(res_hi[0]); close(res_lo[0]); close(res_lo[1]);
        cpu_set_t set; CPU_ZERO(&set); CPU_SET(1, &set);
        sched_setaffinity(0, sizeof(set), &set);
        char ch = 0; read(go_w[0], &ch, 1);
        uint64_t c0 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        spin_for_wall_ms(400);
        uint64_t c1 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        uint64_t ms = (c1 - c0) / 1000000ULL;
        write(res_hi[1], &ms, sizeof(ms));
        _exit(0);
    }
    pid_t p_lo = fork();
    if (p_lo == 0) {
        close(go_w[1]); close(res_lo[0]); close(res_hi[0]); close(res_hi[1]);
        cpu_set_t set; CPU_ZERO(&set); CPU_SET(1, &set);
        sched_setaffinity(0, sizeof(set), &set);
        char ch = 0; read(go_w[0], &ch, 1);
        uint64_t c0 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        spin_for_wall_ms(400);
        uint64_t c1 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        uint64_t ms = (c1 - c0) / 1000000ULL;
        write(res_lo[1], &ms, sizeof(ms));
        _exit(0);
    }
    close(go_w[0]); close(res_hi[1]); close(res_lo[1]);
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)p_hi);
    write_str_file("/sys/fs/cgroup/m4_whi/cgroup.procs", pbuf);
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)p_lo);
    write_str_file("/sys/fs/cgroup/m4_wlo/cgroup.procs", pbuf);
    write(go_w[1], "12", 2);
    uint64_t hi_ms = 0, lo_ms = 0;
    read(res_hi[0], &hi_ms, sizeof(hi_ms));
    read(res_lo[0], &lo_ms, sizeof(lo_ms));
    close(go_w[1]); close(res_hi[0]); close(res_lo[0]);
    waitpid(p_hi, NULL, 0);
    waitpid(p_lo, NULL, 0);

    int ok = (e_cmax == 0) && (cmax_cpu_ms < 160) && (nr_throt > 0 && throt_usec > 0)
        && (lo_ms > 0 && hi_ms * 10 > lo_ms * 18);
    char det[192];
    snprintf(det, sizeof(det),
             "cmax_cpu_ms=%llu nr_throt=%llu throt_us=%llu hi_ms=%llu lo_ms=%llu",
             (unsigned long long)cmax_cpu_ms, (unsigned long long)nr_throt,
             (unsigned long long)throt_usec, (unsigned long long)hi_ms,
             (unsigned long long)lo_ms);
    report_case("a63_cgroup_cpu_weight_and_max", ok, det);
}

/* ---------- Case 6: memory.high throttling + io.max bandwidth cap ---------- */
static void test_a63_cgroup_mem_high_and_io_max(void) {
    mkdir("/sys/fs/cgroup/m4_mhi", 0755);
    write_str_file("/sys/fs/cgroup/m4_mhi/memory.max", "max\n");
    int e_mhi = write_str_file("/sys/fs/cgroup/m4_mhi/memory.high", "2097152\n");

    int go[2], res[2];
    pipe(go); pipe(res);
    pid_t pm = fork();
    if (pm == 0) {
        close(go[1]); close(res[0]);
        char c = 0; read(go[0], &c, 1);
        size_t sz = 4 * 1024 * 1024;
        volatile uint8_t *m = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint64_t t0 = now_ns(CLOCK_MONOTONIC);
        if (m != MAP_FAILED) {
            for (size_t off = 0; off < sz; off += 4096) {
                m[off] = (uint8_t)(off >> 12);
            }
            munmap((void *)m, sz);
        }
        uint64_t dt_ms = (now_ns(CLOCK_MONOTONIC) - t0) / 1000000ULL;
        write(res[1], &dt_ms, sizeof(dt_ms));
        _exit(0);
    }
    close(go[0]); close(res[1]);
    char pbuf[32];
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)pm);
    write_str_file("/sys/fs/cgroup/m4_mhi/cgroup.procs", pbuf);
    write(go[1], "1", 1);
    uint64_t mem_ms = 0;
    read(res[0], &mem_ms, sizeof(mem_ms));
    close(go[1]); close(res[0]);
    int mst = 0;
    waitpid(pm, &mst, 0);
    char mev[256] = {0};
    read_str_file("/sys/fs/cgroup/m4_mhi/memory.events", mev, sizeof(mev));
    uint64_t high_cnt = 0;
    const char *hp = strstr(mev, "high ");
    if (hp) high_cnt = strtoull(hp + 5, NULL, 10);

    /* io.max: set 254:0 rbps=262144 (256 KiB/s), read 384 KiB in 32 KiB chunks */
    mkdir("/sys/fs/cgroup/m4_iomax", 0755);
    int e_iomax = write_str_file("/sys/fs/cgroup/m4_iomax/io.max", "254:0 rbps=262144\n");
    pipe(go); pipe(res);
    pid_t pio = fork();
    if (pio == 0) {
        close(go[1]); close(res[0]);
        char c = 0; read(go[0], &c, 1);
        int fd = open("/dev/vda", O_RDONLY);
        uint8_t *buf = malloc(32768);
        uint64_t t0 = now_ns(CLOCK_MONOTONIC);
        int ok_io = (fd >= 0 && buf != NULL);
        if (ok_io) {
            for (int i = 0; i < 12; i++) {
                ssize_t n = pread(fd, buf, 32768, (off_t)(i * 32768));
                if (n != 32768) { ok_io = 0; break; }
            }
        }
        uint64_t dt_ms = ok_io ? (now_ns(CLOCK_MONOTONIC) - t0) / 1000000ULL : 0;
        if (fd >= 0) close(fd);
        free(buf);
        write(res[1], &dt_ms, sizeof(dt_ms));
        _exit(0);
    }
    close(go[0]); close(res[1]);
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)pio);
    write_str_file("/sys/fs/cgroup/m4_iomax/cgroup.procs", pbuf);
    write(go[1], "1", 1);
    uint64_t io_ms = 0;
    read(res[0], &io_ms, sizeof(io_ms));
    close(go[1]); close(res[0]);
    waitpid(pio, NULL, 0);

    int ok = (e_mhi == 0) && WIFEXITED(mst) && (WEXITSTATUS(mst) == 0)
        && (high_cnt > 0) && (mem_ms >= 2)
        && (e_iomax == 0) && (io_ms >= 250);
    char det[192];
    snprintf(det, sizeof(det),
             "mhi_err=%d high_cnt=%llu mem_ms=%llu iomax_err=%d io_ms=%llu",
             e_mhi, (unsigned long long)high_cnt, (unsigned long long)mem_ms,
             e_iomax, (unsigned long long)io_ms);
    report_case("a63_cgroup_mem_high_and_io_max", ok, det);
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--m4-exit0") == 0) _exit(0);
    if (argc > 0 && argv[0] && argv[0][0] == '/') g_self = argv[0];
    test_a61_selinux_binary_policydb();
    test_a61_selinux_procattr_policy();
    test_a62_iptables_packet_filtering();
    test_a62_fail_closed_stubs();
    test_a63_cgroup_device_bpf();
    test_a63_cgroup_cpu_weight_and_max();
    test_a63_cgroup_mem_high_and_io_max();
    return g_fail ? 1 : 0;
}
