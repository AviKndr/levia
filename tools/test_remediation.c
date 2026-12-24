/* Regression probes for the defects the 2026-12-10 plan-progress check found
 * after M1-M4a. Each case is written to FAIL on the image built before its
 * fix (.build/a7-inherited-snapshot/Image.baseline-0637) and PASS after it.
 * Cases whose expectation is a Linux behaviour can also be run on the stock
 * kernel (tools/verify_remediation.py --kernel .build/vm/stock-linux-7.3-arm64.Image).
 *
 * Output: "RM_CASE <name> PASS|FAIL detail=<...>"
 */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/bpf.h>
#include <linux/android/binder.h>
#include <linux/android/binderfs.h>
#include <linux/capability.h>
#include <netinet/in.h>
#include <netinet/ip.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <linux/filter.h>
#include <linux/futex.h>
#include <link.h>
#include <linux/netlink.h>
#include <linux/seccomp.h>
#include <linux/xfrm.h>
#include <signal.h>
#include <stddef.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/ioctl.h>
#include <sys/shm.h>
#include <sys/sendfile.h>
#include <sys/uio.h>
#include <termios.h>
#include <sys/auxv.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/mman.h>
#include <sys/personality.h>
#include <net/if.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <time.h>
#include <unistd.h>

#ifndef __NR_bpf
#define __NR_bpf 280
#endif
#ifndef BPF_PROG_TYPE_CGROUP_SKB
#define BPF_PROG_TYPE_CGROUP_SKB 8
#endif
#ifndef TIOCGPTN
#define TIOCGPTN 0x80045430
#endif
#ifndef TIOCSPTLCK
#define TIOCSPTLCK 0x40045431
#endif

#define IPT_SO_SET_REPLACE 64
#define IPT_SO_GET_INFO 64
#define IPT_SO_GET_ENTRIES 65
#define IPT_ENTRY_HDR_LEN 112
#define XT_STD_TARGET_LEN 40
#define XT_ERR_TARGET_LEN 64

#define INSN_RAW(c, d, s, o, i) \
    ((struct bpf_insn){ .code = (c), .dst_reg = (d), .src_reg = (s), .off = (o), .imm = (i) })

static int g_fail = 0;

static void report_case(const char *name, int ok, const char *detail) {
    printf("RM_CASE %s %s detail=%s\n", name, ok ? "PASS" : "FAIL", detail ? detail : "");
    fflush(stdout);
    if (!ok) g_fail = 1;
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

static void put_u16_le(uint8_t *p, uint16_t v) { p[0] = v & 0xff; p[1] = v >> 8; }
static void put_u32_le(uint8_t *p, uint32_t v) {
    p[0] = v & 0xff; p[1] = (v >> 8) & 0xff; p[2] = (v >> 16) & 0xff; p[3] = v >> 24;
}
static uint64_t get_u64_le(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 7; i >= 0; i--) v = (v << 8) | p[i];
    return v;
}

static void ensure_cgroup2(void) {
    mkdir("/sys/fs/cgroup", 0755);
    (void)mount("cgroup2", "/sys/fs/cgroup", "cgroup2", 0, NULL);
}

/* ------------------------------------------------------------------------ */
/* iptables: a filter table with INPUT rules from `rules`, everything else ACCEPT */

struct ipt_rule {
    uint16_t proto;
    const uint8_t *matches; /* concatenated xt_entry_match blobs */
    uint32_t mlen;
    int32_t verdict;        /* -1 DROP, -2 ACCEPT */
};

static uint8_t *g_ipt_orig_info;
static uint8_t *g_ipt_orig_blob;
static uint32_t g_ipt_orig_n, g_ipt_orig_sz;

static int ipt_save(void) {
    int rs = socket(AF_INET, SOCK_RAW, IPPROTO_RAW);
    if (rs < 0) return -errno;
    g_ipt_orig_info = calloc(1, 84);
    memcpy(g_ipt_orig_info, "filter", 6);
    socklen_t ilen = 84;
    if (getsockopt(rs, IPPROTO_IP, IPT_SO_GET_INFO, g_ipt_orig_info, &ilen) != 0) {
        int e = errno;
        close(rs);
        return -e;
    }
    g_ipt_orig_n = g_ipt_orig_info[76] | (g_ipt_orig_info[77] << 8) | (g_ipt_orig_info[78] << 16) | ((uint32_t)g_ipt_orig_info[79] << 24);
    g_ipt_orig_sz = g_ipt_orig_info[80] | (g_ipt_orig_info[81] << 8) | (g_ipt_orig_info[82] << 16) | ((uint32_t)g_ipt_orig_info[83] << 24);
    g_ipt_orig_blob = calloc(1, 40 + g_ipt_orig_sz);
    memcpy(g_ipt_orig_blob, "filter", 6);
    put_u32_le(g_ipt_orig_blob + 32, g_ipt_orig_sz);
    socklen_t elen = 40 + g_ipt_orig_sz;
    int rc = getsockopt(rs, IPPROTO_IP, IPT_SO_GET_ENTRIES, g_ipt_orig_blob, &elen) == 0 ? 0 : -errno;
    close(rs);
    return rc;
}

static int ipt_restore(void) {
    if (!g_ipt_orig_blob) return -EINVAL;
    int rs = socket(AF_INET, SOCK_RAW, IPPROTO_RAW);
    if (rs < 0) return -errno;
    uint8_t *rest = calloc(1, 96 + g_ipt_orig_sz);
    memcpy(rest, "filter", 6);
    put_u32_le(rest + 32, 0x0e);
    put_u32_le(rest + 36, g_ipt_orig_n);
    put_u32_le(rest + 40, g_ipt_orig_sz);
    memcpy(rest + 44, g_ipt_orig_info + 36, 20);
    memcpy(rest + 64, g_ipt_orig_info + 56, 20);
    memcpy(rest + 96, g_ipt_orig_blob + 40, g_ipt_orig_sz);
    int rc = setsockopt(rs, IPPROTO_IP, IPT_SO_SET_REPLACE, rest, 96 + g_ipt_orig_sz) == 0 ? 0 : -errno;
    free(rest);
    close(rs);
    return rc;
}

/* Installs a filter table whose `hook` chain (1 INPUT, 3 OUTPUT) holds
 * `rules`; every other chain is empty with an ACCEPT policy. Returns 0 or
 * -errno. *esz_out gets the entries size. */
static int ipt_install_hook(int hook, const struct ipt_rule *rules, int nrules, uint32_t *esz_out) {
    const uint32_t std_sz = IPT_ENTRY_HDR_LEN + XT_STD_TARGET_LEN;
    const uint32_t err_sz = IPT_ENTRY_HDR_LEN + XT_ERR_TARGET_LEN;
    uint32_t rules_sz = 0;
    for (int i = 0; i < nrules; i++) rules_sz += IPT_ENTRY_HDR_LEN + rules[i].mlen + XT_STD_TARGET_LEN;
    uint32_t esz = rules_sz + 3 * std_sz + err_sz;
    uint8_t *rep = calloc(1, 96 + esz);
    memcpy(rep, "filter", 6);
    put_u32_le(rep + 32, 0x0e);
    put_u32_le(rep + 36, (uint32_t)nrules + 4);
    put_u32_le(rep + 40, esz);
    uint8_t *e = rep + 96;
    uint32_t off = 0;
    for (int h = 1; h <= 3; h++) {
        put_u32_le(rep + 44 + h * 4, off); /* hook_entry */
        if (h == hook) {
            for (int i = 0; i < nrules; i++) {
                uint8_t *b = e + off;
                put_u16_le(b + 80, rules[i].proto);
                put_u16_le(b + 88, (uint16_t)(IPT_ENTRY_HDR_LEN + rules[i].mlen));
                put_u16_le(b + 90, (uint16_t)(IPT_ENTRY_HDR_LEN + rules[i].mlen + XT_STD_TARGET_LEN));
                memcpy(b + IPT_ENTRY_HDR_LEN, rules[i].matches, rules[i].mlen);
                uint8_t *t = b + IPT_ENTRY_HDR_LEN + rules[i].mlen;
                put_u16_le(t, XT_STD_TARGET_LEN);
                put_u32_le(t + 32, (uint32_t)rules[i].verdict);
                off += IPT_ENTRY_HDR_LEN + rules[i].mlen + XT_STD_TARGET_LEN;
            }
        }
        put_u32_le(rep + 64 + h * 4, off); /* underflow: the chain's ACCEPT policy */
        uint8_t *b = e + off;
        put_u16_le(b + 88, IPT_ENTRY_HDR_LEN);
        put_u16_le(b + 90, IPT_ENTRY_HDR_LEN + XT_STD_TARGET_LEN);
        put_u16_le(b + IPT_ENTRY_HDR_LEN, XT_STD_TARGET_LEN);
        put_u32_le(b + IPT_ENTRY_HDR_LEN + 32, (uint32_t)-2);
        off += std_sz;
    }
    uint8_t *b = e + off;
    put_u16_le(b + 88, IPT_ENTRY_HDR_LEN);
    put_u16_le(b + 90, IPT_ENTRY_HDR_LEN + XT_ERR_TARGET_LEN);
    put_u16_le(b + IPT_ENTRY_HDR_LEN, XT_ERR_TARGET_LEN);
    memcpy(b + IPT_ENTRY_HDR_LEN + 2, "ERROR", 5);
    int rs = socket(AF_INET, SOCK_RAW, IPPROTO_RAW);
    if (rs < 0) { free(rep); return -errno; }
    int rc = setsockopt(rs, IPPROTO_IP, IPT_SO_SET_REPLACE, rep, 96 + esz) == 0 ? 0 : -errno;
    close(rs);
    free(rep);
    if (esz_out) *esz_out = esz;
    return rc;
}

static int ipt_install(const struct ipt_rule *rules, int nrules, uint32_t *esz_out) {
    return ipt_install_hook(1, rules, nrules, esz_out);
}

/* Packet counter of the INPUT rule at index `idx` (rules laid out as installed). */
static int64_t ipt_rule_pcnt(const struct ipt_rule *rules, int idx, uint32_t esz) {
    int rs = socket(AF_INET, SOCK_RAW, IPPROTO_RAW);
    if (rs < 0) return -1;
    uint8_t *blob = calloc(1, 40 + esz);
    memcpy(blob, "filter", 6);
    put_u32_le(blob + 32, esz);
    socklen_t len = 40 + esz;
    int64_t r = -1;
    if (getsockopt(rs, IPPROTO_IP, IPT_SO_GET_ENTRIES, blob, &len) == 0) {
        uint32_t off = 0;
        for (int i = 0; i < idx; i++) off += IPT_ENTRY_HDR_LEN + rules[i].mlen + XT_STD_TARGET_LEN;
        r = (int64_t)get_u64_le(blob + 40 + off + 96);
    }
    free(blob);
    close(rs);
    return r;
}

static size_t xt_match(uint8_t *out, const char *name, uint8_t rev, const void *data, size_t dlen) {
    size_t sz = (32 + dlen + 7) / 8 * 8;
    memset(out, 0, sz);
    put_u16_le(out, (uint16_t)sz);
    memcpy(out + 2, name, strlen(name));
    out[31] = rev;
    memcpy(out + 32, data, dlen);
    return sz;
}

static size_t xt_tcp_dport(uint8_t *out, uint16_t port) {
    uint8_t d[12] = {0};
    put_u16_le(d + 0, 0); put_u16_le(d + 2, 65535);
    put_u16_le(d + 4, port); put_u16_le(d + 6, port);
    return xt_match(out, "tcp", 0, d, sizeof(d));
}

static size_t xt_udp_dport(uint8_t *out, uint16_t port) {
    uint8_t d[10] = {0};
    put_u16_le(d + 0, 0); put_u16_le(d + 2, 65535);
    put_u16_le(d + 4, port); put_u16_le(d + 6, port);
    return xt_match(out, "udp", 0, d, sizeof(d));
}

static int udp_loopback_delivered(uint16_t port) {
    int rx = socket(AF_INET, SOCK_DGRAM, 0);
    int tx = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = htons(port) };
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    int got = -1;
    if (rx >= 0 && tx >= 0 && bind(rx, (struct sockaddr *)&a, sizeof(a)) == 0) {
        sendto(tx, "rmxt", 4, 0, (struct sockaddr *)&a, sizeof(a));
        struct pollfd p = { .fd = rx, .events = POLLIN };
        got = (poll(&p, 1, 100) > 0 && recv(rx, (char[8]){0}, 8, MSG_DONTWAIT) == 4) ? 1 : 0;
    }
    if (rx >= 0) close(rx);
    if (tx >= 0) close(tx);
    return got;
}

/* A drop rule for UDP over loopback must apply even when no raw socket is
 * open (the M4 probe kept one open, which disabled the fast path that skipped
 * the filter). */
static void case_xt_udp_loopback_no_raw_socket(void) {
    const uint16_t port = 18531;
    uint8_t m[64];
    struct ipt_rule r = { IPPROTO_UDP, m, (uint32_t)xt_udp_dport(m, port), -1 };
    int set = ipt_install(&r, 1, NULL); /* the raw socket is closed again inside */
    int drop = udp_loopback_delivered(port);
    int pass = udp_loopback_delivered(port + 1);
    char det[96];
    snprintf(det, sizeof(det), "set=%d delivered_drop_port=%d delivered_other=%d", set, drop, pass);
    report_case("xt_udp_loopback_no_raw_socket", set == 0 && drop == 0 && pass == 1, det);
}

/* `-m policy` (xt_policy). Android netd's startup iptables-restore installs
 * `-m policy --pol ipsec --dir in|out -j RETURN`; refusing the match made
 * netd exit and the boot stall. The match must load, honour its direction
 * flags, and on plain loopback UDP (no sec path) `--pol ipsec` must not match
 * while `--pol none` must. Linux policy_mt_check rejects a rule with neither
 * --dir in nor --dir out, or more than 4 elements, with EINVAL. */
static size_t xt_policy(uint8_t *out, uint16_t flags, uint16_t len) {
    uint8_t d[308] = {0};
    put_u16_le(d + 304, flags);
    put_u16_le(d + 306, len);
    return xt_match(out, "policy", 0, d, sizeof(d));
}

static void case_xt_policy_match(void) {
    const uint16_t port = 18537;
    uint8_t m[512];
    size_t ul = xt_udp_dport(m, port);
    struct ipt_rule r = { IPPROTO_UDP, m, 0, -1 };
    r.mlen = (uint32_t)(ul + xt_policy(m + ul, 0x1 /* in */, 1));
    int set_ipsec = ipt_install(&r, 1, NULL);
    int got_ipsec = udp_loopback_delivered(port);
    r.mlen = (uint32_t)(ul + xt_policy(m + ul, 0x1 | 0x4 /* in, none */, 0));
    int set_none = ipt_install(&r, 1, NULL);
    int got_none = udp_loopback_delivered(port);
    r.mlen = (uint32_t)(ul + xt_policy(m + ul, 0, 1));
    int set_nodir = ipt_install(&r, 1, NULL);
    r.mlen = (uint32_t)(ul + xt_policy(m + ul, 0x1, 5));
    int set_toolong = ipt_install(&r, 1, NULL);
    char det[160];
    snprintf(det, sizeof(det), "set_ipsec=%d delivered=%d set_none=%d delivered=%d set_nodir=%d set_5elem=%d",
             set_ipsec, got_ipsec, set_none, got_none, set_nodir, set_toolong);
    report_case("xt_policy_match", set_ipsec == 0 && got_ipsec == 1 && set_none == 0 && got_none == 0 &&
                set_nodir == -EINVAL && set_toolong == -EINVAL, det);
}

/* One NETLINK_XFRM request; returns the kernel's ack (0 or -errno). */
static int xfrm_req(uint16_t type, const void *payload, size_t plen) {
    int sk = socket(AF_NETLINK, SOCK_RAW, NETLINK_XFRM);
    if (sk < 0) return -errno;
    uint8_t buf[1024];
    memset(buf, 0, sizeof(buf));
    struct nlmsghdr *nh = (struct nlmsghdr *)buf;
    nh->nlmsg_len = NLMSG_LENGTH(plen);
    nh->nlmsg_type = type;
    nh->nlmsg_flags = NLM_F_REQUEST | NLM_F_ACK;
    nh->nlmsg_seq = 1;
    if (plen) memcpy(NLMSG_DATA(nh), payload, plen);
    struct sockaddr_nl sa = { .nl_family = AF_NETLINK };
    int rc = -EIO;
    if (sendto(sk, buf, nh->nlmsg_len, 0, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        rc = -errno;
    } else {
        uint8_t r[512];
        ssize_t n = recv(sk, r, sizeof(r), 0);
        struct nlmsghdr *rh = (struct nlmsghdr *)r;
        if (n >= (ssize_t)NLMSG_LENGTH(sizeof(int)) && rh->nlmsg_type == NLMSG_ERROR) rc = *(int *)NLMSG_DATA(rh);
    }
    close(sk);
    return rc;
}

static size_t nla_put(uint8_t *p, uint16_t type, const void *data, size_t len) {
    struct nlattr *a = (struct nlattr *)p;
    a->nla_len = (uint16_t)(NLA_HDRLEN + len);
    a->nla_type = type;
    memcpy(p + NLA_HDRLEN, data, len);
    return NLA_ALIGN(a->nla_len);
}

static void xfrm_lft_inf(struct xfrm_lifetime_cfg *l) {
    l->soft_byte_limit = l->hard_byte_limit = XFRM_INF;
    l->soft_packet_limit = l->hard_packet_limit = XFRM_INF;
}

/* Transport-mode ESP (rfc4106 AES-GCM) on 127.0.0.1 for UDP to `port`: one
 * SA and an OUT and an IN policy. Returns 0 or the first -errno. */
static int xfrm_lo_udp_setup(uint16_t port) {
    uint8_t p[512];
    memset(p, 0, sizeof(p));
    struct xfrm_usersa_info *sa = (struct xfrm_usersa_info *)p;
    sa->sel.family = AF_INET;
    sa->id.daddr.a4 = htonl(INADDR_LOOPBACK);
    sa->id.spi = htonl(0x7e570001);
    sa->id.proto = IPPROTO_ESP;
    sa->saddr.a4 = htonl(INADDR_LOOPBACK);
    sa->family = AF_INET;
    sa->mode = XFRM_MODE_TRANSPORT;
    sa->reqid = 0x7e57;
    sa->replay_window = 32;
    xfrm_lft_inf(&sa->lft);
    uint8_t aead[sizeof(struct xfrm_algo_aead) + 20];
    memset(aead, 0x11, sizeof(aead));
    struct xfrm_algo_aead *ag = (struct xfrm_algo_aead *)aead;
    memset(ag->alg_name, 0, sizeof(ag->alg_name));
    strcpy(ag->alg_name, "rfc4106(gcm(aes))");
    ag->alg_key_len = 160; /* 128-bit key + 32-bit salt */
    ag->alg_icv_len = 128;
    size_t off = sizeof(*sa) + nla_put(p + sizeof(*sa), XFRMA_ALG_AEAD, aead, sizeof(aead));
    int rc = xfrm_req(XFRM_MSG_NEWSA, p, off);
    if (rc != 0) return rc;
    for (int dir = XFRM_POLICY_IN; dir <= XFRM_POLICY_OUT; dir++) {
        memset(p, 0, sizeof(p));
        struct xfrm_userpolicy_info *pi = (struct xfrm_userpolicy_info *)p;
        pi->sel.daddr.a4 = htonl(INADDR_LOOPBACK);
        pi->sel.saddr.a4 = htonl(INADDR_LOOPBACK);
        pi->sel.dport = htons(port);
        pi->sel.dport_mask = 0xffff;
        pi->sel.family = AF_INET;
        pi->sel.prefixlen_d = 32;
        pi->sel.prefixlen_s = 32;
        pi->sel.proto = IPPROTO_UDP;
        xfrm_lft_inf(&pi->lft);
        pi->priority = 0x100;
        pi->dir = (uint8_t)dir;
        pi->action = XFRM_POLICY_ALLOW;
        struct xfrm_user_tmpl tm;
        memset(&tm, 0, sizeof(tm));
        tm.id.daddr.a4 = htonl(INADDR_LOOPBACK);
        tm.id.proto = IPPROTO_ESP;
        tm.family = AF_INET;
        tm.saddr.a4 = htonl(INADDR_LOOPBACK);
        tm.reqid = 0x7e57;
        tm.mode = XFRM_MODE_TRANSPORT;
        tm.aalgos = tm.ealgos = tm.calgos = ~0u;
        off = sizeof(*pi) + nla_put(p + sizeof(*pi), XFRMA_TMPL, &tm, sizeof(tm));
        rc = xfrm_req(XFRM_MSG_NEWPOLICY, p, off);
        if (rc != 0) return rc;
    }
    return 0;
}

static void xfrm_flush_all(void) {
    struct xfrm_usersa_flush f = { .proto = 255 /* IPSEC_PROTO_ANY */ };
    (void)xfrm_req(XFRM_MSG_FLUSHSA, &f, sizeof(f));
    (void)xfrm_req(XFRM_MSG_FLUSHPOLICY, NULL, 0);
}

/* `-m policy` against real IPsec traffic: UDP to `port` over loopback runs
 * through a transport-mode ESP SA. The decapsulated packet carries a sec
 * path, so INPUT `--dir in --pol ipsec` drops it and `--pol none` lets it
 * through (the plain-UDP case in xt_policy_match shows the reverse); on
 * OUTPUT the packet has an xfrm bundle, so `--dir out --pol ipsec` drops it
 * and `--pol none` does not. */
static void case_xt_policy_ipsec_loopback(void) {
    const uint16_t port = 18539;
    int xs = xfrm_lo_udp_setup(port);
    int plain = udp_loopback_delivered(port); /* through ESP, no filter rules yet */
    uint8_t m[512];
    size_t ul = xt_udp_dport(m, port);
    struct ipt_rule r = { IPPROTO_UDP, m, 0, -1 };
    int got[4], set[4];
    const uint16_t flags[4] = { 0x1, 0x1 | 0x4, 0x2, 0x2 | 0x4 }; /* in, in+none, out, out+none */
    for (int k = 0; k < 4; k++) {
        r.mlen = (uint32_t)(ul + xt_policy(m + ul, flags[k], (flags[k] & 0x4) ? 0 : 1));
        set[k] = ipt_install_hook(k < 2 ? 1 : 3, &r, 1, NULL);
        got[k] = udp_loopback_delivered(port);
    }
    xfrm_flush_all();
    char det[200];
    snprintf(det, sizeof(det),
             "xfrm=%d delivered_no_rules=%d in_ipsec=%d/%d in_none=%d/%d out_ipsec=%d/%d out_none=%d/%d (set/delivered)",
             xs, plain, set[0], got[0], set[1], got[1], set[2], got[2], set[3], got[3]);
    report_case("xt_policy_ipsec_loopback",
                xs == 0 && plain == 1 && set[0] == 0 && got[0] == 0 && set[1] == 0 && got[1] == 1 &&
                set[2] == 0 && got[2] == 0 && set[3] == 0 && got[3] == 1, det);
}

/* systemd's per-unit keyring setup (setup_keyring) run by many processes at
 * once: join a new anonymous session keyring, add "invocation_id" to it and
 * restrict that key with KEYCTL_SETPERM. A session keyring belongs to the
 * process's credentials, so one process joining a new one must never move
 * another process's, whether or not they share a POSIX session. Levia kept
 * them per session id, and NixOS boots failed now and then with
 * "Failed to restrict invocation ID permission: Permission denied"
 * (status=237/KEYRING). Child exit codes: step*50 + errno (step 1 join,
 * 2 add_key, 3 setperm, 4 session keyring no longer the joined one). */
static long keyctl5(int cmd, unsigned long a2, unsigned long a3, unsigned long a4, unsigned long a5) {
    return syscall(__NR_keyctl, cmd, a2, a3, a4, a5);
}

/* exit-code histogram: "code:count,..." for the codes seen */
static void keyring_hist(const int *hist, char *out, size_t cap) {
    size_t n = 0;
    out[0] = 0;
    for (int c = 1; c < 256 && n + 12 < cap; c++)
        if (hist[c]) n += (size_t)snprintf(out + n, cap - n, "%s%d:%d", n ? "," : "", c, hist[c]);
    if (!n) snprintf(out, cap, "none");
}

static int keyring_setup_child(int own_session) {
    if (own_session) setsid();
    long ring = keyctl5(1 /* KEYCTL_JOIN_SESSION_KEYRING */, 0, 0, 0, 0);
    if (ring < 0) return 50 + (errno < 50 ? errno : 49);
    uint8_t id[16];
    memset(id, (int)(getpid() & 0xff), sizeof(id));
    long key = syscall(__NR_add_key, "user", "invocation_id", id, sizeof(id), -3 /* KEY_SPEC_SESSION_KEYRING */);
    if (key < 0) return 100 + (errno < 50 ? errno : 49);
    /* KEY_POS_VIEW|READ|SEARCH | KEY_USR_VIEW|READ|SEARCH, as systemd sets it */
    if (keyctl5(5 /* KEYCTL_SETPERM */, (unsigned long)key, 0x0b0b0000, 0, 0) < 0) return 150 + (errno < 50 ? errno : 49);
    usleep(2000);
    long now_ring = keyctl5(0 /* KEYCTL_GET_KEYRING_ID */, (unsigned long)-3, 0, 0, 0);
    if (now_ring != ring) return 200;
    return 0;
}

static void case_keyring_join_session_parallel(void) {
    enum { NPROC = 24, ROUNDS = 6 };
    int fails[2] = { 0, 0 }, runs[2] = { 0, 0 };
    static int hist[2][256];
    memset(hist, 0, sizeof(hist));
    for (int variant = 0; variant < 2; variant++) {
        for (int r = 0; r < ROUNDS; r++) {
            int gate[2];
            if (pipe(gate) != 0) break;
            pid_t kids[NPROC];
            for (int i = 0; i < NPROC; i++) {
                kids[i] = fork();
                if (kids[i] == 0) {
                    char c;
                    close(gate[1]);
                    (void)read(gate[0], &c, 1); /* start together */
                    _exit(keyring_setup_child(variant == 0));
                }
            }
            close(gate[0]);
            close(gate[1]);
            for (int i = 0; i < NPROC; i++) {
                int st = 0;
                if (kids[i] <= 0 || waitpid(kids[i], &st, 0) != kids[i]) { fails[variant]++; continue; }
                runs[variant]++;
                int code = WIFEXITED(st) ? WEXITSTATUS(st) : 255;
                if (code != 0) {
                    fails[variant]++;
                    hist[variant][code & 0xff]++;
                }
            }
        }
    }
    char h0[96], h1[96], det[260];
    keyring_hist(hist[0], h0, sizeof(h0));
    keyring_hist(hist[1], h1, sizeof(h1));
    snprintf(det, sizeof(det), "own_session: %d/%d failed (codes %s); shared_session: %d/%d failed (codes %s)",
             fails[0], runs[0], h0, fails[1], runs[1], h1);
    report_case("keyring_join_session_parallel", fails[0] == 0 && fails[1] == 0 && runs[0] == NPROC * ROUNDS &&
                runs[1] == NPROC * ROUNDS, det);
}

/* systemd's executor, step for step: pid 1 spawns each unit with vfork+exec
 * and the executor runs setsid(), then setup_keyring(): (for User= units)
 * setregid/setreuid of the real ids to the service user, JOIN, (KeyringMode=
 * shared) LINK the user keyring into the new session keyring, back to root,
 * add_key "invocation_id" to the session keyring, SETPERM it. Every exec'd
 * child must get through. Exit code: step*40 + errno (1 setsid, 2 join,
 * 3 link, 4 add_key, 5 setperm, 6 ids back). */
static int keyring_exec_child(int dance, int shared) {
    if (setsid() < 0) return 40 + (errno < 40 ? errno : 39);
    if (dance) {
        if (setregid(65534, (gid_t)-1) < 0 || setreuid(65534, (uid_t)-1) < 0) return 239;
    }
    long ring = keyctl5(1, 0, 0, 0, 0);
    if (ring < 0) return 80 + (errno < 40 ? errno : 39);
    if (shared && keyctl5(8 /* KEYCTL_LINK */, (unsigned long)-4, (unsigned long)-3, 0, 0) < 0)
        return 120 + (errno < 40 ? errno : 39);
    if (dance) {
        if (setreuid(0, (uid_t)-1) < 0 || setregid(0, (gid_t)-1) < 0) return 240 + (errno < 15 ? errno : 14);
    }
    uint8_t id[16];
    memset(id, (int)(getpid() & 0xff), sizeof(id));
    long key = syscall(__NR_add_key, "user", "invocation_id", id, sizeof(id), -3);
    if (key < 0) return 160 + (errno < 40 ? errno : 39);
    if (keyctl5(5, (unsigned long)key, 0x0b0b0000, 0, 0) < 0) return 200 + (errno < 39 ? errno : 38);
    return 0;
}

static void case_keyring_systemd_exec_flow(void) {
    enum { NPROC = 24, ROUNDS = 6 };
    static int hist[256];
    memset(hist, 0, sizeof(hist));
    int fails = 0, runs = 0;
    for (int r = 0; r < ROUNDS; r++) {
        pid_t kids[NPROC];
        for (int i = 0; i < NPROC; i++) {
            char a_dance[2] = { (char)('0' + (i % 3 == 1)), 0 };
            char a_shared[2] = { (char)('0' + (i % 2)), 0 };
            char *argv[] = { "test_remediation", "--keyring-exec-child", a_dance, a_shared, NULL };
            kids[i] = vfork();
            if (kids[i] == 0) {
                execv("/proc/self/exe", argv);
                _exit(255);
            }
        }
        for (int i = 0; i < NPROC; i++) {
            int st = 0;
            if (kids[i] <= 0 || waitpid(kids[i], &st, 0) != kids[i]) { fails++; continue; }
            runs++;
            int code = WIFEXITED(st) ? WEXITSTATUS(st) : 254;
            if (code != 0) { fails++; hist[code & 0xff]++; }
        }
    }
    char h[96], det[200];
    keyring_hist(hist, h, sizeof(h));
    snprintf(det, sizeof(det), "%d/%d exec'd executors failed (codes %s)", fails, runs, h);
    report_case("keyring_systemd_exec_flow", fails == 0 && runs == NPROC * ROUNDS, det);
}

/* The session keyring is inherited at fork and stays the child's across
 * setsid(); a child joining a new one leaves the parent's alone. */
static void case_keyring_session_inherited_at_fork(void) {
    int pfd[2];
    if (pipe(pfd) != 0) { report_case("keyring_session_inherited_at_fork", 0, "pipe failed"); return; }
    pid_t helper = fork();
    if (helper == 0) {
        close(pfd[0]);
        int res = 0;
        long ring = keyctl5(1, 0, 0, 0, 0);
        long key = ring < 0 ? -1 : syscall(__NR_add_key, "user", "inherit_probe", "x", 1, -3);
        if (ring < 0 || key < 0) res = 1;
        long child_ring = -1, child_found = -1, child_joined = -1;
        if (!res) {
            int cfd[2];
            if (pipe(cfd) != 0) _exit(2);
            pid_t c = fork();
            if (c == 0) {
                close(cfd[0]);
                long v[3];
                setsid();
                v[0] = keyctl5(0, (unsigned long)-3, 0, 0, 0);
                v[1] = keyctl5(10 /* KEYCTL_SEARCH */, (unsigned long)-3, (unsigned long)"user",
                               (unsigned long)"inherit_probe", 0);
                v[2] = keyctl5(1, 0, 0, 0, 0);
                (void)!write(cfd[1], v, sizeof(v));
                _exit(0);
            }
            close(cfd[1]);
            long v[3] = { -1, -1, -1 };
            (void)!read(cfd[0], v, sizeof(v));
            waitpid(c, NULL, 0);
            child_ring = v[0];
            child_found = v[1];
            child_joined = v[2];
        }
        long after = keyctl5(0, (unsigned long)-3, 0, 0, 0);
        long out[6] = { ring, key, child_ring, child_found, child_joined, after };
        (void)!write(pfd[1], out, sizeof(out));
        _exit(res);
    }
    close(pfd[1]);
    long o[6] = { -1, -1, -1, -1, -1, -1 };
    ssize_t got = read(pfd[0], o, sizeof(o));
    close(pfd[0]);
    waitpid(helper, NULL, 0);
    int ok = got == (ssize_t)sizeof(o) && o[0] > 0 && o[1] > 0 && o[2] == o[0] && o[3] == o[1] && o[4] > 0 &&
             o[4] != o[0] && o[5] == o[0];
    char det[200];
    snprintf(det, sizeof(det), "ring=%ld key=%ld child_ring=%ld child_search=%ld child_join=%ld parent_after=%ld", o[0],
             o[1], o[2], o[3], o[4], o[5]);
    report_case("keyring_session_inherited_at_fork", ok, det);
}

/* kselftest openat2/rename_attack_test, condensed. A child swaps root/a/c and
 * root/b with RENAME_EXCHANGE in a loop while we open paths under root/a with
 * RESOLVE_BENEATH / RESOLVE_IN_ROOT. (1) "c" alone must always resolve: the
 * exchange is atomic to lookups, so a/c always exists. (2)
 * "c/../../c/../.." x18 must never leave a: Linux fails a ".." step with
 * EAGAIN when a rename ran during the lookup (handle_dots, rename_lock);
 * ENOENT or an fd other than a counts as an escape, as in the kselftest. */
struct ra_open_how { uint64_t flags, mode, resolve; };
static long ra_openat2(int dfd, const char *p, uint64_t resolve) {
    struct ra_open_how how = { 0x200000 /* O_PATH */, 0, resolve };
    long r = syscall(437 /* __NR_openat2 */, dfd, p, &how, sizeof(how));
    return r < 0 ? -errno : r;
}

static int ra_same(int a, int b) {
    struct stat sa, sb;
    return fstat(a, &sa) == 0 && fstat(b, &sb) == 0 && sa.st_dev == sb.st_dev && sa.st_ino == sb.st_ino;
}

static void case_openat2_rename_attack(void) {
    enum { ROUNDS_C = 100000, ROUNDS_ATTACK = 200000 };
    char dir[] = "/tmp/ra.XXXXXX";
    if (!mkdtemp(dir)) { report_case("openat2_rename_attack", 0, "mkdtemp failed"); return; }
    int dfd = open(dir, O_PATH | O_DIRECTORY);
    mkdirat(dfd, "a", 0755);
    mkdirat(dfd, "b", 0755);
    mkdirat(dfd, "a/c", 0755);
    int afd = openat(dfd, "a", O_PATH | O_DIRECTORY);
    pid_t kid = fork();
    if (kid == 0) {
        prctl(PR_SET_PDEATHSIG, SIGKILL);
        for (;;) syscall(__NR_renameat2, dfd, "a/c", dfd, "b", 2 /* RENAME_EXCHANGE */);
    }
    const char *victim =
        "c/../../c/../../c/../../c/../../c/../../c/../../c/../../c/../../c/../../c/../../c/../../c/../../"
        "c/../../c/../../c/../../c/../../c/../../c/../..";
    int c_enoent = 0, c_other = 0, c_retry = 0;
    for (int i = 0; i < ROUNDS_C; i++) {
        long fd = ra_openat2(afd, "c", 0x08 /* RESOLVE_BENEATH */);
        if (fd >= 0) close((int)fd);
        else if (fd == -ENOENT) c_enoent++;
        /* EXDEV: Linux complete_walk() refuses a result that a racing rename
         * moved outside the root; EAGAIN: retry. Neither is an escape. */
        else if (fd == -EAGAIN || fd == -EXDEV) c_retry++;
        else c_other++;
    }
    int esc[2] = { 0, 0 }, eagain[2] = { 0, 0 }, exdev[2] = { 0, 0 }, ok[2] = { 0, 0 }, other[2] = { 0, 0 };
    for (int m = 0; m < 2; m++) {
        uint64_t res = m == 0 ? 0x08 : 0x10;
        for (int i = 0; i < ROUNDS_ATTACK; i++) {
            long fd = ra_openat2(afd, victim, res);
            if (fd >= 0) {
                if (ra_same((int)fd, afd)) ok[m]++; else esc[m]++;
                close((int)fd);
            } else if (fd == -EAGAIN) eagain[m]++;
            else if (fd == -EXDEV) exdev[m]++;
            else if (fd == -ENOENT) esc[m]++;
            else other[m]++;
        }
    }
    kill(kid, SIGKILL);
    waitpid(kid, NULL, 0);
    char det[300];
    snprintf(det, sizeof(det),
             "c_alone: enoent=%d exdev_or_eagain=%d other=%d/%d; BENEATH: escapes=%d eagain=%d exdev=%d ok=%d other=%d; "
             "IN_ROOT: escapes=%d eagain=%d exdev=%d ok=%d other=%d",
             c_enoent, c_retry, c_other, ROUNDS_C, esc[0], eagain[0], exdev[0], ok[0], other[0], esc[1], eagain[1], exdev[1],
             ok[1], other[1]);
    report_case("openat2_rename_attack", c_enoent == 0 && c_other == 0 && esc[0] == 0 && esc[1] == 0 && other[0] == 0 &&
                other[1] == 0, det);
}

static uint16_t csum16(const void *data, size_t len, uint32_t sum) {
    const uint8_t *p = data;
    while (len > 1) { sum += (p[0] << 8) | p[1]; p += 2; len -= 2; }
    if (len) sum += p[0] << 8;
    while (sum >> 16) sum = (sum & 0xffff) + (sum >> 16);
    return (uint16_t)~sum;
}

/* An unsolicited TCP ACK (no SYN, no connection) is NEW to conntrack, so a
 * `--state ESTABLISHED -j ACCEPT` rule must not count it. */
static void case_xt_unsolicited_ack_not_established(void) {
    const uint16_t port = 18533;
    uint8_t m1[160], m2[64];
    size_t l1 = xt_tcp_dport(m1, port);
    uint32_t est = 2; /* XT_STATE_BIT(IP_CT_ESTABLISHED) */
    l1 += xt_match(m1 + l1, "state", 0, &est, sizeof(est));
    size_t l2 = xt_tcp_dport(m2, port);
    struct ipt_rule rules[2] = {
        { IPPROTO_TCP, m1, (uint32_t)l1, -2 },
        { IPPROTO_TCP, m2, (uint32_t)l2, -1 },
    };
    uint32_t esz = 0;
    int set = ipt_install(rules, 2, &esz);
    int sent = -1;
    int rs = socket(AF_INET, SOCK_RAW, IPPROTO_TCP);
    if (rs >= 0) {
        uint8_t seg[20] = {0};
        put_u16_le(seg, htons(40001));
        put_u16_le(seg + 2, htons(port));
        uint32_t seq = htonl(0x12345678), ack = htonl(0x9abcdef0);
        memcpy(seg + 4, &seq, 4);
        memcpy(seg + 8, &ack, 4);
        seg[12] = 5 << 4;
        seg[13] = 0x10; /* ACK */
        put_u16_le(seg + 14, htons(65535));
        uint8_t ph[12] = { 127, 0, 0, 1, 127, 0, 0, 1, 0, IPPROTO_TCP, 0, 20 };
        uint32_t s0 = 0;
        for (int i = 0; i < 12; i += 2) s0 += (ph[i] << 8) | ph[i + 1];
        uint16_t c = csum16(seg, 20, s0);
        seg[16] = c >> 8;
        seg[17] = c & 0xff;
        struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = 0 };
        a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        sent = (int)sendto(rs, seg, 20, 0, (struct sockaddr *)&a, sizeof(a));
        close(rs);
    }
    usleep(50000);
    int64_t acc = ipt_rule_pcnt(rules, 0, esz);
    int64_t drp = ipt_rule_pcnt(rules, 1, esz);
    char det[128];
    snprintf(det, sizeof(det), "set=%d sent=%d est_accept_pcnt=%lld drop_pcnt=%lld",
             set, sent, (long long)acc, (long long)drp);
    report_case("xt_unsolicited_ack_not_established", set == 0 && sent == 20 && acc == 0 && drp >= 1, det);
}

/* ------------------------------------------------------------------------ */
/* A cgroup INET_INGRESS program that denies everything must see TCP data
 * before it reaches the reader's buffer (read() of more than 256 bytes used to
 * copy first and filter afterwards). */
static void case_tcp_ingress_filter_before_copy(void) {
    ensure_cgroup2();
    mkdir("/sys/fs/cgroup/rm_ingress", 0755);
    /* Deny packets longer than 200 bytes: the handshake passes (Linux runs
     * the program at arrival, so deny-all would also drop the SYN-ACK), the
     * 1500-byte data does not. */
    struct bpf_insn insns[] = {
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, BPF_REG_2, BPF_REG_1, 0, 0), /* skb->len */
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, BPF_REG_0, 0, 0, 1),
        INSN_RAW(BPF_JMP | BPF_JLE | BPF_K, BPF_REG_2, 0, 1, 200),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, BPF_REG_0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    union bpf_attr pa;
    memset(&pa, 0, sizeof(pa));
    pa.prog_type = BPF_PROG_TYPE_CGROUP_SKB;
    pa.expected_attach_type = BPF_CGROUP_INET_INGRESS;
    pa.insn_cnt = sizeof(insns) / sizeof(insns[0]);
    pa.insns = (uint64_t)(uintptr_t)insns;
    pa.license = (uint64_t)(uintptr_t)"GPL";
    int pfd = (int)syscall(__NR_bpf, BPF_PROG_LOAD, &pa, sizeof(pa));
    int cgfd = open("/sys/fs/cgroup/rm_ingress", O_RDONLY | O_DIRECTORY);

    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = htons(18535) };
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    int on = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &on, sizeof(on));
    int lrc = (bind(lfd, (struct sockaddr *)&a, sizeof(a)) == 0 && listen(lfd, 4) == 0) ? 0 : -errno;

    int go[2], res[2];
    pipe(go);
    pipe(res);
    pid_t pid = fork();
    if (pid == 0) {
        close(go[1]);
        close(res[0]);
        char c;
        read(go[0], &c, 1); /* now in rm_ingress with the program attached */
        int s = socket(AF_INET, SOCK_STREAM, 0);
        printf("RM_DBG ingress: child connecting\n");
        int cr = connect(s, (struct sockaddr *)&a, sizeof(a));
        printf("RM_DBG ingress: connect=%d errno=%d\n", cr, cr ? errno : 0);
        char *buf = calloc(1, 4096);
        struct pollfd p = { .fd = s, .events = POLLIN };
        int pr = poll(&p, 1, 1000);
        fcntl(s, F_SETFL, O_NONBLOCK);
        ssize_t n = read(s, buf, 2048);
        int e = errno;
        int leaked = 0;
        for (int i = 0; i < 2048; i++) if (buf[i] == 'L') { leaked = 1; break; }
        int out[5] = { cr, pr, (int)n, n < 0 ? e : 0, leaked };
        write(res[1], out, sizeof(out));
        _exit(0);
    }
    close(go[0]);
    close(res[1]);
    char pbuf[32];
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)pid);
    int mv = write_str_file("/sys/fs/cgroup/rm_ingress/cgroup.procs", pbuf);
    int att = -1;
    if (pfd >= 0 && cgfd >= 0) {
        union bpf_attr aa;
        memset(&aa, 0, sizeof(aa));
        aa.target_fd = cgfd;
        aa.attach_bpf_fd = pfd;
        aa.attach_type = BPF_CGROUP_INET_INGRESS;
        att = (int)syscall(__NR_bpf, BPF_PROG_ATTACH, &aa, sizeof(aa));
    }
    printf("RM_DBG ingress: pfd=%d att=%d mv=%d\n", pfd, att, mv);
    write(go[1], "g", 1);
    struct pollfd lp = { .fd = lfd, .events = POLLIN };
    int as = poll(&lp, 1, 3000) > 0 ? accept(lfd, NULL, NULL) : -1;
    printf("RM_DBG ingress: accept=%d\n", as);
    char payload[1500];
    memset(payload, 'L', sizeof(payload));
    ssize_t w = as >= 0 ? write(as, payload, sizeof(payload)) : -1;
    int out[5] = { -9, -9, -9, -9, -9 };
    read(res[0], out, sizeof(out));
    waitpid(pid, NULL, 0);
    if (att == 0) {
        union bpf_attr da;
        memset(&da, 0, sizeof(da));
        da.target_fd = cgfd;
        da.attach_bpf_fd = pfd;
        da.attach_type = BPF_CGROUP_INET_INGRESS;
        syscall(__NR_bpf, BPF_PROG_DETACH, &da, sizeof(da));
    }
    if (as >= 0) close(as);
    close(lfd);
    close(go[1]);
    close(res[0]);
    if (cgfd >= 0) close(cgfd);
    if (pfd >= 0) close(pfd);
    rmdir("/sys/fs/cgroup/rm_ingress");
    char det[160];
    snprintf(det, sizeof(det), "pfd=%d att=%d mv=%d listen=%d sent=%zd connect=%d poll=%d read=%d errno=%d leaked=%d",
             pfd, att, mv, lrc, w, out[0], out[1], out[2], out[3], out[4]);
    int ok = pfd >= 0 && att == 0 && mv == 0 && lrc == 0 && w == (ssize_t)sizeof(payload) && out[0] == 0
        && out[4] == 0 && out[2] <= 0;
    report_case("tcp_ingress_filter_before_copy", ok, det);
}

/* ------------------------------------------------------------------------ */
/* PTY slots: master close and last slave close race to free the slot. A
 * double free makes a slot in use by another pty allocatable again, which
 * shows up as two live ptys with the same number. */
static atomic_int g_pty_gen, g_pty_done, g_pty_stop;
static int g_pty_m, g_pty_s;
static atomic_uchar g_pty_inuse[4096];
static atomic_int g_pty_dups, g_pty_allocs;

static void *pty_closer(void *arg) {
    int which = (int)(intptr_t)arg;
    int seen = 0;
    while (!atomic_load(&g_pty_stop)) {
        int g = atomic_load(&g_pty_gen);
        if (g == seen) continue;
        seen = g;
        close(which == 0 ? g_pty_m : g_pty_s);
        atomic_fetch_add(&g_pty_done, 1);
    }
    return NULL;
}

static int pty_claim(int fd) {
    unsigned n = 0;
    if (ioctl(fd, TIOCGPTN, &n) != 0 || n >= 4096) return -1;
    if (atomic_exchange(&g_pty_inuse[n], 1)) atomic_fetch_add(&g_pty_dups, 1);
    atomic_fetch_add(&g_pty_allocs, 1);
    return (int)n;
}

static void *pty_churner(void *arg) {
    (void)arg;
    while (!atomic_load(&g_pty_stop)) {
        int m = open("/dev/ptmx", O_RDWR | O_NOCTTY);
        if (m < 0) continue;
        int n = pty_claim(m);
        sched_yield();
        if (n >= 0) atomic_store(&g_pty_inuse[n], 0);
        close(m);
    }
    return NULL;
}

static void case_pty_slot_release_race(void) {
    pthread_t a, b, c;
    pthread_create(&a, NULL, pty_closer, (void *)(intptr_t)0);
    pthread_create(&b, NULL, pty_closer, (void *)(intptr_t)1);
    pthread_create(&c, NULL, pty_churner, NULL);
    int iters = 0, opens = 0;
    uint64_t end = now_ns(CLOCK_MONOTONIC) + 4000000000ULL;
    while (now_ns(CLOCK_MONOTONIC) < end && iters < 20000) {
        iters++;
        int m = open("/dev/ptmx", O_RDWR | O_NOCTTY);
        if (m < 0) continue;
        int zero = 0;
        ioctl(m, TIOCSPTLCK, &zero);
        int n = pty_claim(m);
        char path[32];
        snprintf(path, sizeof(path), "/dev/pts/%d", n);
        int s = open(path, O_RDWR | O_NOCTTY);
        if (s < 0) {
            if (n >= 0) atomic_store(&g_pty_inuse[n], 0);
            close(m);
            continue;
        }
        opens++;
        if (n >= 0) atomic_store(&g_pty_inuse[n], 0);
        g_pty_m = m;
        g_pty_s = s;
        atomic_store(&g_pty_done, 0);
        atomic_fetch_add(&g_pty_gen, 1);
        while (atomic_load(&g_pty_done) < 2) { }
    }
    atomic_store(&g_pty_stop, 1);
    atomic_fetch_add(&g_pty_gen, 1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    pthread_join(c, NULL);
    char det[128];
    snprintf(det, sizeof(det), "iters=%d pairs=%d allocs=%d dup_numbers=%d", iters, opens,
             atomic_load(&g_pty_allocs), atomic_load(&g_pty_dups));
    report_case("pty_slot_release_race", opens > 100 && atomic_load(&g_pty_dups) == 0, det);
}

/* ------------------------------------------------------------------------ */
/* Only a mount in the caller's own namespace makes rmdir/unlink fail with
 * EBUSY (Linux is_local_mountpoint); mounts other namespaces placed on the
 * removed inode are detached (Linux detach_mounts). */
static int count_mounts_with(const char *needle) {
    FILE *f = fopen("/proc/self/mounts", "r");
    if (!f) return -1;
    char line[512];
    int n = 0;
    while (fgets(line, sizeof(line), f)) if (strstr(line, needle)) n++;
    fclose(f);
    return n;
}

static void case_mountpoint_ebusy_is_namespace_local(void) {
    mkdir("/tmp/rm_mnt", 0755);
    mkdir("/tmp/rm_mnt/a", 0755);
    mkdir("/tmp/rm_mnt/b", 0755);
    close(open("/tmp/rm_mnt/f", O_CREAT | O_WRONLY, 0644));
    close(open("/tmp/rm_mnt/g", O_CREAT | O_WRONLY, 0644));
    int ready[2], go[2], res[2];
    pipe(ready); pipe(go); pipe(res);
    pid_t pid = fork();
    if (pid == 0) {
        int r[6] = { -1, -1, -1, -1, -1, -1 };
        r[0] = unshare(CLONE_NEWNS) == 0 ? 0 : errno;
        mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL);
        r[1] = mount("/tmp/rm_mnt/b", "/tmp/rm_mnt/a", NULL, MS_BIND, NULL) == 0 ? 0 : errno;
        r[2] = mount("/tmp/rm_mnt/g", "/tmp/rm_mnt/f", NULL, MS_BIND, NULL) == 0 ? 0 : errno;
        r[3] = rmdir("/tmp/rm_mnt/a") == 0 ? 0 : errno; /* local mountpoint: EBUSY */
        write(ready[1], "r", 1);
        char c;
        read(go[0], &c, 1);
        r[4] = count_mounts_with("/tmp/rm_mnt/a");
        r[5] = count_mounts_with("/tmp/rm_mnt/f");
        write(res[1], r, sizeof(r));
        _exit(0);
    }
    char c;
    read(ready[0], &c, 1);
    int rm_dir = rmdir("/tmp/rm_mnt/a") == 0 ? 0 : errno;
    int rm_file = unlink("/tmp/rm_mnt/f") == 0 ? 0 : errno;
    write(go[1], "g", 1);
    int r[6] = { -9, -9, -9, -9, -9, -9 };
    read(res[0], r, sizeof(r));
    waitpid(pid, NULL, 0);
    char det[192];
    snprintf(det, sizeof(det),
             "unshare=%d bind_dir=%d bind_file=%d child_rmdir_own_mnt=%d host_rmdir=%d host_unlink=%d child_mnts_left=%d/%d",
             r[0], r[1], r[2], r[3], rm_dir, rm_file, r[4], r[5]);
    int ok = r[0] == 0 && r[1] == 0 && r[2] == 0 && r[3] == EBUSY && rm_dir == 0 && rm_file == 0
        && r[4] == 0 && r[5] == 0;
    report_case("mountpoint_ebusy_is_namespace_local", ok, det);
}

/* ------------------------------------------------------------------------ */
/* Sticky directory: euid 0 without CAP_FOWNER may not unlink another user's
 * file in a directory owned by a third user (Linux check_sticky). */
static int drop_cap_effective(int cap) {
    struct __user_cap_header_struct h = { _LINUX_CAPABILITY_VERSION_3, 0 };
    struct __user_cap_data_struct d[2];
    if (syscall(SYS_capget, &h, d) != 0) return -errno;
    d[cap / 32].effective &= ~(1u << (cap % 32));
    if (syscall(SYS_capset, &h, d) != 0) return -errno;
    return 0;
}

static void case_sticky_unlink_needs_cap_fowner(void) {
    mkdir("/tmp/rm_sticky", 01777);
    chmod("/tmp/rm_sticky", 01777);
    chown("/tmp/rm_sticky", 2000, 2000);
    close(open("/tmp/rm_sticky/victim", O_CREAT | O_WRONLY, 0644));
    chown("/tmp/rm_sticky/victim", 1000, 1000);
    close(open("/tmp/rm_sticky/control", O_CREAT | O_WRONLY, 0644));
    chown("/tmp/rm_sticky/control", 1000, 1000);
    int res[2];
    pipe(res);
    pid_t pid = fork();
    if (pid == 0) {
        int out[2];
        out[0] = drop_cap_effective(CAP_FOWNER);
        out[1] = unlink("/tmp/rm_sticky/victim") == 0 ? 0 : errno;
        write(res[1], out, sizeof(out));
        _exit(0);
    }
    int out[2] = { -9, -9 };
    read(res[0], out, sizeof(out));
    waitpid(pid, NULL, 0);
    int ctl = unlink("/tmp/rm_sticky/control") == 0 ? 0 : errno; /* with CAP_FOWNER */
    struct stat st;
    int still = stat("/tmp/rm_sticky/victim", &st) == 0;
    char det[128];
    snprintf(det, sizeof(det), "capset=%d unlink_without_fowner=%d victim_present=%d unlink_with_fowner=%d",
             out[0], out[1], still, ctl);
    report_case("sticky_unlink_needs_cap_fowner", out[0] == 0 && out[1] == EPERM && still && ctl == 0, det);
}

/* ------------------------------------------------------------------------ */
/* io_uring NOP/READ batches behave the same with or without submit fast
 * paths: 16 SQEs in one io_uring_enter (8 NOP, 8 sequential 4 KiB READs),
 * three of them IOSQE_CQE_SKIP_SUCCESS, plus one READ of a bad fd that must
 * still post -EBADF even with CQE_SKIP_SUCCESS. Checks the CQE count, every
 * user_data/res pair and the bytes read. */
struct rm_sqring_off { uint32_t head, tail, ring_mask, ring_entries, flags, dropped, array, resv1; uint64_t user_addr; };
struct rm_cqring_off { uint32_t head, tail, ring_mask, ring_entries, overflow, cqes, flags, resv1; uint64_t user_addr; };
struct rm_uring_params {
    uint32_t sq_entries, cq_entries, flags, sq_thread_cpu, sq_thread_idle, features, wq_fd, resv[3];
    struct rm_sqring_off sq_off;
    struct rm_cqring_off cq_off;
};
struct rm_sqe {
    uint8_t opcode, flags; uint16_t ioprio; int32_t fd; uint64_t off, addr; uint32_t len, rw_flags;
    uint64_t user_data; uint16_t buf_index, personality; int32_t splice_fd_in; uint64_t addr3, pad2;
};
struct rm_cqe { uint64_t user_data; int32_t res; uint32_t flags; };
#define RM_OP_NOP 0
#define RM_OP_READ 22
#define RM_SKIP_SUCCESS (1U << 6)

static void case_iouring_nop_read_batch(void) {
    char det[256] = "";
    const int npages = 8;
    int fd = open("/tmp/rm_uring_data", O_CREAT | O_RDWR | O_TRUNC, 0600);
    static uint8_t pat[8 * 4096];
    for (size_t i = 0; i < sizeof(pat); i++) pat[i] = (uint8_t)(i * 7 + i / 4096);
    int wok = fd >= 0 && write(fd, pat, sizeof(pat)) == (ssize_t)sizeof(pat);
    struct rm_uring_params p;
    memset(&p, 0, sizeof(p));
    int ring = (int)syscall(__NR_io_uring_setup, 32, &p);
    if (!wok || ring < 0) {
        snprintf(det, sizeof(det), "setup: write_ok=%d ring=%d errno=%d", wok, ring, errno);
        report_case("iouring_nop_read_batch", 0, det);
        return;
    }
    size_t sq_sz = p.sq_off.array + p.sq_entries * 4;
    size_t cq_sz = p.cq_off.cqes + p.cq_entries * sizeof(struct rm_cqe);
    uint8_t *sq = mmap(NULL, sq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring, 0);
    uint8_t *cq = mmap(NULL, cq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring, 0x8000000ULL);
    struct rm_sqe *sqes = mmap(NULL, p.sq_entries * sizeof(struct rm_sqe), PROT_READ | PROT_WRITE,
                               MAP_SHARED | MAP_POPULATE, ring, 0x10000000ULL);
    if (sq == MAP_FAILED || cq == MAP_FAILED || sqes == MAP_FAILED) {
        snprintf(det, sizeof(det), "mmap errno=%d", errno);
        report_case("iouring_nop_read_batch", 0, det);
        return;
    }
    uint32_t sq_mask = *(uint32_t *)(sq + p.sq_off.ring_mask);
    uint32_t cq_mask = *(uint32_t *)(cq + p.cq_off.ring_mask);
    uint32_t *sq_tail = (uint32_t *)(sq + p.sq_off.tail);
    uint32_t *sq_array = (uint32_t *)(sq + p.sq_off.array);
    uint32_t *cq_head = (uint32_t *)(cq + p.cq_off.head);
    uint32_t *cq_tail = (uint32_t *)(cq + p.cq_off.tail);
    struct rm_cqe *cqes = (struct rm_cqe *)(cq + p.cq_off.cqes);
    static uint8_t bufs[8][4096];
    memset(bufs, 0, sizeof(bufs));
    /* expected res per user_data (1..17); -1000 = must not post a CQE */
    int expect[18];
    for (int i = 0; i < 18; i++) expect[i] = -1000;
    uint32_t t = __atomic_load_n(sq_tail, __ATOMIC_ACQUIRE);
    int n = 0;
    for (int i = 0; i < 17; i++) {
        struct rm_sqe e;
        memset(&e, 0, sizeof(e));
        e.user_data = (uint64_t)(i + 1);
        if (i < 8) {
            e.opcode = RM_OP_NOP;
            if (i == 2 || i == 5) e.flags = RM_SKIP_SUCCESS;
            expect[i + 1] = (e.flags & RM_SKIP_SUCCESS) ? -1000 : 0;
        } else if (i < 16) {
            int pg = i - 8;
            e.opcode = RM_OP_READ;
            e.fd = fd;
            e.off = (uint64_t)pg * 4096;
            e.addr = (uint64_t)(uintptr_t)bufs[pg];
            e.len = 4096;
            if (pg == 3) e.flags = RM_SKIP_SUCCESS;
            expect[i + 1] = (e.flags & RM_SKIP_SUCCESS) ? -1000 : 4096;
        } else {
            e.opcode = RM_OP_READ;
            e.fd = 9999;
            e.addr = (uint64_t)(uintptr_t)bufs[0];
            e.len = 16;
            e.flags = RM_SKIP_SUCCESS;
            expect[i + 1] = -EBADF;
        }
        sqes[(t + n) & sq_mask] = e;
        sq_array[(t + n) & sq_mask] = (t + n) & sq_mask;
        n++;
    }
    __atomic_store_n(sq_tail, t + n, __ATOMIC_RELEASE);
    /* 6 NOP + 7 READ completions, plus the failed READ: CQE_SKIP_SUCCESS
     * never suppresses an error CQE. */
    int want_cqes = 0;
    for (int i = 1; i <= 17; i++) if (expect[i] != -1000) want_cqes++;
    int sub = (int)syscall(__NR_io_uring_enter, ring, n, want_cqes, 1 /* GETEVENTS */, NULL, 0);
    int sub_err = sub < 0 ? errno : 0;
    usleep(50000);
    int got[18];
    for (int i = 0; i < 18; i++) got[i] = -1000;
    int ncqe = 0, bad_ud = 0;
    uint32_t h = __atomic_load_n(cq_head, __ATOMIC_ACQUIRE);
    while (h != __atomic_load_n(cq_tail, __ATOMIC_ACQUIRE)) {
        struct rm_cqe c = cqes[h & cq_mask];
        if (c.user_data >= 1 && c.user_data <= 17) got[c.user_data] = c.res; else bad_ud++;
        ncqe++;
        h++;
    }
    __atomic_store_n(cq_head, h, __ATOMIC_RELEASE);
    int mism = 0, first_bad = 0;
    for (int i = 1; i <= 17; i++) if (got[i] != expect[i]) { mism++; if (!first_bad) first_bad = i; }
    int data_ok = memcmp(bufs, pat, sizeof(bufs)) == 0;
    snprintf(det, sizeof(det), "submitted=%d(err %d) cqes=%d/%d mismatches=%d first_bad_ud=%d (got %d want %d) bad_ud=%d data_ok=%d",
             sub, sub_err, ncqe, want_cqes, mism, first_bad, first_bad ? got[first_bad] : 0, first_bad ? expect[first_bad] : 0,
             bad_ud, data_ok);
    report_case("iouring_nop_read_batch", sub == n && ncqe == want_cqes && mism == 0 && bad_ud == 0 && data_ok, det);
    close(ring);
    close(fd);
    unlink("/tmp/rm_uring_data");
    (void)npages;
}

/* ------------------------------------------------------------------------ */
/* fs.protected_hardlinks (Linux may_linkat): with the sysctl set, uid 1000
 * may not hard-link a root file it cannot read+write, a setuid file or a
 * fifo; it may link a world-rw regular file and its own file. With the
 * sysctl at 0 (the stock default) the unreadable link is allowed again. */
static int write_sysctl(const char *path, const char *val) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) return errno;
    int r = write(fd, val, strlen(val)) < 0 ? errno : 0;
    close(fd);
    return r;
}

static void hl_child(int out_fd, int nres, const char **srcs, const char *dst_pfx) {
    pid_t pid = fork();
    if (pid == 0) {
        int out[8] = {0};
        if (setgid(1000) != 0 || setuid(1000) != 0) _exit(2);
        for (int i = 0; i < nres; i++) {
            char dst[96];
            snprintf(dst, sizeof(dst), "%s%d", dst_pfx, i);
            out[i] = link(srcs[i], dst) == 0 ? 0 : errno;
        }
        write(out_fd, out, sizeof(out));
        _exit(0);
    }
    waitpid(pid, NULL, 0);
}

static void case_protected_hardlinks(void) {
    mkdir("/tmp/rm_hl", 01777);
    chmod("/tmp/rm_hl", 01777);
    const char *files[] = { "/tmp/rm_hl/ro_root", "/tmp/rm_hl/suid_root", "/tmp/rm_hl/rw_root", "/tmp/rm_hl/own" };
    const mode_t modes[] = { 0400, 04666, 0666, 0600 };
    for (int i = 0; i < 4; i++) {
        close(open(files[i], O_CREAT | O_WRONLY | O_TRUNC, 0600));
        chmod(files[i], modes[i]);
    }
    chown("/tmp/rm_hl/own", 1000, 1000);
    mkfifo("/tmp/rm_hl/fifo_root", 0666);
    chmod("/tmp/rm_hl/fifo_root", 0666);
    int res[2];
    pipe(res);
    int w1 = write_sysctl("/proc/sys/fs/protected_hardlinks", "1\n");
    const char *on_srcs[] = { "/tmp/rm_hl/ro_root", "/tmp/rm_hl/suid_root", "/tmp/rm_hl/fifo_root",
                              "/tmp/rm_hl/rw_root", "/tmp/rm_hl/own" };
    hl_child(res[1], 5, on_srcs, "/tmp/rm_hl/on");
    int on[8] = { -9, -9, -9, -9, -9 };
    read(res[0], on, sizeof(on));
    int w0 = write_sysctl("/proc/sys/fs/protected_hardlinks", "0\n");
    const char *off_srcs[] = { "/tmp/rm_hl/ro_root" };
    hl_child(res[1], 1, off_srcs, "/tmp/rm_hl/off");
    int off[8] = { -9 };
    read(res[0], off, sizeof(off));
    char det[192];
    snprintf(det, sizeof(det), "sysctl_w=%d/%d on: ro=%d suid=%d fifo=%d rw=%d own=%d off: ro=%d",
             w1, w0, on[0], on[1], on[2], on[3], on[4], off[0]);
    report_case("protected_hardlinks", w1 == 0 && w0 == 0 && on[0] == EPERM && on[1] == EPERM
                && on[2] == EPERM && on[3] == 0 && on[4] == 0 && off[0] == 0, det);
}

/* ------------------------------------------------------------------------ */
/* cpu.weight must work for cgroups whose id is past 256 (ids are never reused). */
static void spin_for_wall_ms(uint64_t wall_ms) {
    uint64_t end = now_ns(CLOCK_MONOTONIC) + wall_ms * 1000000ULL;
    volatile uint64_t sink = 0;
    while (now_ns(CLOCK_MONOTONIC) < end) for (int i = 0; i < 200; i++) sink += (uint64_t)i;
    (void)sink;
}

static pid_t weight_spinner(int go_fd, int res_fd) {
    pid_t p = fork();
    if (p == 0) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(1, &set);
        sched_setaffinity(0, sizeof(set), &set);
        char ch = 0;
        read(go_fd, &ch, 1);
        uint64_t c0 = now_ns(CLOCK_THREAD_CPUTIME_ID);
        spin_for_wall_ms(400);
        uint64_t ms = (now_ns(CLOCK_THREAD_CPUTIME_ID) - c0) / 1000000ULL;
        write(res_fd, &ms, sizeof(ms));
        _exit(0);
    }
    return p;
}

static void case_cpu_weight_high_cgroup_ids(void) {
    ensure_cgroup2();
    char path[96];
    for (int i = 0; i < 300; i++) {
        snprintf(path, sizeof(path), "/sys/fs/cgroup/rm_burn%d", i);
        mkdir(path, 0755);
        rmdir(path);
    }
    mkdir("/sys/fs/cgroup/rm_whi", 0755);
    mkdir("/sys/fs/cgroup/rm_wlo", 0755);
    int e1 = write_str_file("/sys/fs/cgroup/rm_whi/cpu.weight", "400\n");
    int e2 = write_str_file("/sys/fs/cgroup/rm_wlo/cpu.weight", "100\n");
    int go[2], rh[2], rl[2];
    pipe(go); pipe(rh); pipe(rl);
    pid_t ph = weight_spinner(go[0], rh[1]);
    pid_t pl = weight_spinner(go[0], rl[1]);
    char pbuf[32];
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)ph);
    int m1 = write_str_file("/sys/fs/cgroup/rm_whi/cgroup.procs", pbuf);
    snprintf(pbuf, sizeof(pbuf), "%d\n", (int)pl);
    int m2 = write_str_file("/sys/fs/cgroup/rm_wlo/cgroup.procs", pbuf);
    write(go[1], "12", 2);
    uint64_t hi = 0, lo = 0;
    read(rh[0], &hi, sizeof(hi));
    read(rl[0], &lo, sizeof(lo));
    waitpid(ph, NULL, 0);
    waitpid(pl, NULL, 0);
    rmdir("/sys/fs/cgroup/rm_whi");
    rmdir("/sys/fs/cgroup/rm_wlo");
    char det[128];
    snprintf(det, sizeof(det), "w=%d/%d mv=%d/%d hi_ms=%llu lo_ms=%llu", e1, e2, m1, m2,
             (unsigned long long)hi, (unsigned long long)lo);
    report_case("cpu_weight_high_cgroup_ids", e1 == 0 && e2 == 0 && m1 == 0 && m2 == 0 && lo > 0 && hi * 10 > lo * 18, det);
}

/* Each case runs in its own process with a watchdog, so a hang in one case
 * (or a kernel that lacks a feature) cannot stop the others. */
/* ---- batch 7: diff-suites hang and errno regressions ------------------- */

static volatile sig_atomic_t g_alarm_hit;
static void rm_on_alarm(int s) { (void)s; g_alarm_hit = 1; }
static void rm_arm_alarm(unsigned secs) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = rm_on_alarm; /* no SA_RESTART: a hung call returns EINTR */
    sigaction(SIGALRM, &sa, NULL);
    g_alarm_hit = 0;
    alarm(secs);
}

/* Linux wait_consider_task(): without WEXITED a zombie child can never be
 * reported, so waitid() is ECHILD -- immediately, or once the child exits. */
static void case_waitid_nowexited_zombie(void) {
    char det[200];
    siginfo_t si;
    pid_t c = fork();
    if (c == 0) _exit(0);
    usleep(200000);
    memset(&si, 0, sizeof(si));
    rm_arm_alarm(3);
    errno = 0;
    int r1 = waitid(P_PID, c, &si, WSTOPPED);
    int e1 = errno, hang1 = g_alarm_hit;
    alarm(0);
    int reap1 = waitid(P_PID, c, &si, WEXITED);
    c = fork();
    if (c == 0) { usleep(300000); _exit(0); }
    rm_arm_alarm(3);
    errno = 0;
    int r2 = waitid(P_PID, c, &si, WSTOPPED | WCONTINUED);
    int e2 = errno, hang2 = g_alarm_hit;
    alarm(0);
    int reap2 = waitid(P_PID, c, &si, WEXITED);
    snprintf(det, sizeof(det), "zombie: r=%d errno=%d hang=%d reap=%d; exits_while_waiting: r=%d errno=%d hang=%d reap=%d",
             r1, e1, hang1, reap1, r2, e2, hang2, reap2);
    report_case("waitid_nowexited_zombie",
                r1 == -1 && e1 == ECHILD && !hang1 && reap1 == 0 && r2 == -1 && e2 == ECHILD && !hang2 && reap2 == 0, det);
}

/* check_kill_permission(): SIGCONT reaches a task in the caller's session
 * whatever its credentials; other signals still need kill_ok_by_cred(). */
static void case_kill_sigcont_same_session(void) {
    char det[200];
    int st = 0;
    pid_t t = fork();
    if (t == 0) { raise(SIGSTOP); _exit(0); }
    waitpid(t, &st, WUNTRACED);
    int stopped = WIFSTOPPED(st);
    pid_t s = fork();
    if (s == 0) {
        if (setresgid(65534, 65534, 65534) != 0 || setresuid(65534, 65534, 65534) != 0) _exit(20);
        int term = kill(t, SIGTERM);
        int eterm = errno;
        int cont = kill(t, SIGCONT);
        _exit((term == -1 && eterm == EPERM ? 0 : 1) | (cont == 0 ? 0 : 2));
    }
    waitpid(s, &st, 0);
    int s_code = WIFEXITED(st) ? WEXITSTATUS(st) : 100 + WTERMSIG(st);
    int tst = 0;
    rm_arm_alarm(3);
    pid_t w = waitpid(t, &tst, 0);
    alarm(0);
    if (w != t) { kill(t, SIGKILL); waitpid(t, &tst, 0); }
    snprintf(det, sizeof(det), "stopped=%d sender_code=%d (1=SIGTERM not EPERM, 2=SIGCONT refused) target_continued=%d",
             stopped, s_code, w == t && WIFEXITED(tst) && WEXITSTATUS(tst) == 0);
    report_case("kill_sigcont_same_session", stopped && s_code == 0 && w == t && WIFEXITED(tst) && WEXITSTATUS(tst) == 0, det);
}

struct rm_notif {
    uint64_t id;
    uint32_t pid, flags;
    struct { int32_t nr; uint32_t arch; uint64_t ip; uint64_t args[6]; } data;
};
struct rm_notif_resp { uint64_t id; int64_t val; int32_t error; uint32_t flags; };
#define RM_SECCOMP_SET_MODE_FILTER 1
#define RM_FLAG_NEW_LISTENER (1U << 3)
#define RM_FLAG_TSYNC_ESRCH (1U << 4)
#define RM_FLAG_WAIT_KILLABLE_RECV (1U << 5)
#define RM_RET_ALLOW 0x7fff0000U
#define RM_RET_ERRNO 0x00050000U
#define RM_RET_USER_NOTIF 0x7fc00000U
#define RM_IOCTL_NOTIF_RECV _IOWR('!', 0, struct rm_notif)
#define RM_IOCTL_NOTIF_SEND _IOWR('!', 1, struct rm_notif_resp)

/* filter: getppid -> action, everything else allowed */
static int rm_seccomp_install(unsigned flags, uint32_t action) {
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, 0 /* seccomp_data.nr */),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_getppid, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, action),
        BPF_STMT(BPF_RET | BPF_K, RM_RET_ALLOW),
    };
    struct sock_fprog prog = { .len = 4, .filter = f };
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    return (int)syscall(__NR_seccomp, RM_SECCOMP_SET_MODE_FILTER, flags, &prog);
}

/* seccomp_notify_poll(): POLLIN while a notification waits, POLLOUT once it is
 * received; seccomp_notify_recv(): a non-zeroed buffer is EINVAL. */
static void case_seccomp_listener_recv_poll(void) {
    char det[256];
    int listener = rm_seccomp_install(RM_FLAG_NEW_LISTENER, RM_RET_USER_NOTIF);
    if (listener < 0) {
        snprintf(det, sizeof(det), "install errno=%d", errno);
        report_case("seccomp_listener_recv_poll", 0, det);
        return;
    }
    pid_t c = fork();
    if (c == 0) {
        long r = syscall(__NR_getppid);
        _exit(r == 4242 ? 0 : 1);
    }
    struct pollfd pf = { .fd = listener, .events = POLLIN | POLLOUT };
    int pr1 = poll(&pf, 1, 2000);
    short rev1 = pf.revents;
    struct rm_notif req;
    memset(&req, 0, sizeof(req));
    req.pid = (uint32_t)-1;
    errno = 0;
    int r_bad = ioctl(listener, RM_IOCTL_NOTIF_RECV, &req);
    int e_bad = errno;
    int r_ok = 0;
    if (r_bad != 0) {
        memset(&req, 0, sizeof(req));
        r_ok = ioctl(listener, RM_IOCTL_NOTIF_RECV, &req);
    }
    pf.revents = 0;
    int pr2 = poll(&pf, 1, 2000);
    short rev2 = pf.revents;
    struct rm_notif_resp resp = { .id = req.id, .val = 4242, .error = 0, .flags = 0 };
    int r_send = ioctl(listener, RM_IOCTL_NOTIF_SEND, &resp);
    if (r_send != 0) kill(c, SIGKILL);
    int st = 0;
    waitpid(c, &st, 0);
    snprintf(det, sizeof(det),
             "poll1=%d rev=0x%x recv_garbage=%d errno=%d recv=%d poll2=%d rev=0x%x send=%d child_ok=%d",
             pr1, rev1, r_bad, e_bad, r_ok, pr2, rev2, r_send, WIFEXITED(st) && WEXITSTATUS(st) == 0);
    report_case("seccomp_listener_recv_poll",
                pr1 == 1 && rev1 == POLLIN && r_bad == -1 && e_bad == EINVAL && r_ok == 0 && pr2 == 1 &&
                    rev2 == POLLOUT && r_send == 0 && WIFEXITED(st) && WEXITSTATUS(st) == 0,
                det);
}

static void *rm_getppid_thread(void *arg) { (void)arg; syscall(__NR_getppid); return NULL; }

/* __seccomp_filter(): RET_ERRNO data is capped at MAX_ERRNO; an unknown
 * action kills the whole process; seccomp_set_mode_filter() flag rules. */
static void case_seccomp_actions_and_flags(void) {
    char det[200];
    int st = 0;
    pid_t c = fork();
    if (c == 0) {
        if (rm_seccomp_install(0, RM_RET_ERRNO | 4096) != 0) _exit(10);
        errno = 0;
        long r = syscall(__NR_getppid);
        _exit(r == -1 && errno == 4095 ? 0 : 11);
    }
    waitpid(c, &st, 0);
    int cap_ok = WIFEXITED(st) && WEXITSTATUS(st) == 0;
    int cap_st = st;
    c = fork();
    if (c == 0) {
        if (rm_seccomp_install(0, 0x10000000U) != 0) _exit(10);
        pthread_t th;
        pthread_create(&th, NULL, rm_getppid_thread, NULL);
        pthread_join(th, NULL);
        _exit(42);
    }
    waitpid(c, &st, 0);
    int unk_ok = WIFSIGNALED(st) && WTERMSIG(st) == SIGSYS;
    int unk_st = st;
    errno = 0;
    long f1 = syscall(__NR_seccomp, RM_SECCOMP_SET_MODE_FILTER, RM_FLAG_TSYNC_ESRCH, NULL);
    int e1 = errno;
    errno = 0;
    long f2 = syscall(__NR_seccomp, RM_SECCOMP_SET_MODE_FILTER, RM_FLAG_WAIT_KILLABLE_RECV, NULL);
    int e2 = errno;
    int flags_ok = f1 == -1 && e1 == EFAULT && f2 == -1 && e2 == EINVAL;
    snprintf(det, sizeof(det), "errno_cap=%d(st=0x%x) unknown_kills_process=%d(st=0x%x) tsync_esrch_errno=%d wait_killable_errno=%d",
             cap_ok, cap_st, unk_ok, unk_st, e1, e2);
    report_case("seccomp_actions_and_flags", cap_ok && unk_ok && flags_ok, det);
}

/* unix_poll(): POLLHUP once sk_shutdown == SHUTDOWN_MASK, which the peer's
 * shutdown(SHUT_RDWR) sets; the peer's SHUT_WR alone is POLLIN|POLLRDHUP. */
static void case_unix_shutdown_pollhup(void) {
    char det[160];
    int a[2], b[2];
    socketpair(AF_UNIX, SOCK_STREAM, 0, a);
    socketpair(AF_UNIX, SOCK_STREAM, 0, b);
    shutdown(a[1], SHUT_RDWR);
    shutdown(b[1], SHUT_WR);
    struct pollfd pa = { .fd = a[0], .events = 0 };
    struct pollfd pb = { .fd = b[0], .events = POLLIN | POLLRDHUP };
    int ra = poll(&pa, 1, 1000);
    int rb = poll(&pb, 1, 1000);
    snprintf(det, sizeof(det), "rdwr: poll=%d revents=0x%x; wr_only: poll=%d revents=0x%x", ra, pa.revents, rb, pb.revents);
    report_case("unix_shutdown_pollhup",
                ra == 1 && (pa.revents & POLLHUP) && rb == 1 && pb.revents == (POLLIN | POLLRDHUP), det);
}

static char g_errtab[400];
static void rm_check(const char *name, int ok) {
    if (!ok && strlen(g_errtab) + strlen(name) + 2 < sizeof(g_errtab)) {
        strcat(g_errtab, name);
        strcat(g_errtab, " ");
    }
}
static void *rm_kill_own_tid(void *arg) {
    long r = syscall(SYS_kill, (pid_t)syscall(SYS_gettid), 0);
    *(long *)arg = r == 0 ? 0 : errno;
    return NULL;
}

/* Linux errno rules the batch-1 diff-suites run found broken. */
static void case_errno_table(void) {
    g_errtab[0] = 0;
    char buf[64];
    memset(buf, 'x', sizeof(buf));
    long kres = -1;
    pthread_t th;
    pthread_create(&th, NULL, rm_kill_own_tid, &kres);
    pthread_join(th, NULL);
    rm_check("kill_tid", kres == 0);
    int fds[2];
    errno = 0;
    rm_check("pipe2_flags", syscall(SYS_pipe2, fds, 0xDEAD) == -1 && errno == EINVAL);
    int fd = open("/tmp/rm_errtab", O_CREAT | O_RDWR | O_TRUNC, 0644);
    rm_check("setup_write", write(fd, buf, 16) == 16);
    errno = 0;
    rm_check("pread_llong_max", pread(fd, buf, 16, 0x7fffffffffffffffLL) == -1 && errno == EINVAL);
    errno = 0;
    rm_check("pwrite_llong_max", pwrite(fd, buf, 16, 0x7fffffffffffffffLL) == -1 && errno == EINVAL);
    errno = 0;
    rm_check("symlink_empty", symlink("", "/tmp/rm_errtab_sl") == -1 && errno == ENOENT);
    unlink("/tmp/rm_errtab_sl");
    errno = 0;
    int ur = unlink("/tmp/rm_errtab/");
    int ue = errno;
    struct stat stt;
    rm_check("unlink_trailing_slash", ur == -1 && ue == ENOTDIR && stat("/tmp/rm_errtab", &stt) == 0);
    errno = 0;
    rm_check("rmdir_root", rmdir("/") == -1 && errno == EBUSY);
    int efd = eventfd(0, 0);
    uint64_t big[2] = {1, 1};
    errno = 0;
    rm_check("eventfd_write16", write(efd, big, sizeof(big)) == -1 && errno == EINVAL);
    close(efd);
    int ep = epoll_create1(0);
    int pp[2];
    rm_check("setup_pipe", pipe(pp) == 0);
    errno = 0;
    rm_check("epoll_null_event", epoll_ctl(ep, EPOLL_CTL_ADD, pp[0], NULL) == -1 && errno == EFAULT);
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN;
    errno = 0;
    rm_check("epoll_badfd_before_einval", epoll_ctl(pp[0], EPOLL_CTL_ADD, -1, &ev) == -1 && errno == EBADF);
    symlink("/tmp/rm_errtab", "/tmp/rm_errtab_ln");
    errno = 0;
    int of = open("/tmp/rm_errtab_ln", O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    rm_check("open_dir_nofollow", of == -1 && errno == ENOTDIR);
    if (of >= 0) close(of);
    unlink("/tmp/rm_errtab_ln");
    int out = open("/tmp/rm_errtab2", O_CREAT | O_RDWR | O_TRUNC, 0644);
    int64_t oin = -1, oout = 0;
    errno = 0;
    rm_check("cfr_wrap_eoverflow", syscall(SYS_copy_file_range, fd, &oin, out, &oout, 1, 0) == -1 && errno == EOVERFLOW);
    int mfd = (int)syscall(SYS_memfd_create, "rm", 2 /* MFD_ALLOW_SEALING */);
    int w_setup = (int)write(mfd, "a", 1);
    int sealr = fcntl(mfd, 1033 /* F_ADD_SEALS */, 0x0008 /* F_SEAL_WRITE */);
    int w0 = (int)write(mfd, buf, 0);
    errno = 0;
    int w1 = (int)write(mfd, buf, 1);
    int w1e = errno;
    rm_check("memfd_sealed_zero_write", w_setup == 1 && sealr == 0 && w0 == 0 && w1 == -1 && w1e == EPERM);
    int st = 0;
    pid_t c = fork();
    if (c == 0) {
        sigset_t m;
        sigemptyset(&m);
        sigaddset(&m, SIGXFSZ);
        sigprocmask(SIG_BLOCK, &m, NULL);
        struct rlimit rl = {1024, 1024};
        setrlimit(RLIMIT_FSIZE, &rl);
        int f = open("/tmp/rm_errtab3", O_CREAT | O_RDWR | O_TRUNC, 0644);
        char b[16] = {0};
        errno = 0;
        ssize_t w = pwrite(f, b, 16, 2048);
        int we = errno;
        siginfo_t si;
        memset(&si, 0, sizeof(si));
        struct timespec z = {0, 0};
        int sg = sigtimedwait(&m, &si, &z);
        _exit((w == -1 && we == EFBIG ? 0 : 1) | (sg == SIGXFSZ ? 0 : 2) | (si.si_code == SI_USER ? 0 : 4) |
              (si.si_pid == getpid() ? 0 : 8));
    }
    waitpid(c, &st, 0);
    rm_check("sigxfsz_si_user", WIFEXITED(st) && WEXITSTATUS(st) == 0);
    close(fd);
    close(out);
    close(mfd);
    unlink("/tmp/rm_errtab");
    unlink("/tmp/rm_errtab2");
    unlink("/tmp/rm_errtab3");
    report_case("errno_table", g_errtab[0] == 0, g_errtab[0] ? g_errtab : "all ok");
}

/* ------------------------------------------------------------------------ */
/* rename of a file onto its own parent directory, without DAC capabilities
 * and with the grandparent read-only: do_renameat2()'s ancestor check comes
 * before any permission check, so RENAME_EXCHANGE is EINVAL and a plain
 * rename ENOTEMPTY (b85: EACCES for both; the check named a file by a path
 * walk that only works for directories). */
static void case_rename_file_onto_own_ancestor(void) {
    mkdir("/tmp/rm_ranc", 0755);
    mkdir("/tmp/rm_ranc/sub", 0755);
    close(open("/tmp/rm_ranc/sub/file", O_CREAT | O_WRONLY, 0644));
    chmod("/tmp/rm_ranc", 0555);
    int caps = drop_cap_effective(CAP_DAC_OVERRIDE);
    if (caps == 0) caps = drop_cap_effective(CAP_DAC_READ_SEARCH);
    long x = syscall(SYS_renameat2, AT_FDCWD, "/tmp/rm_ranc/sub/file", AT_FDCWD, "/tmp/rm_ranc/sub", 2 /* RENAME_EXCHANGE */);
    int xe = x == 0 ? 0 : errno;
    long r = syscall(SYS_renameat2, AT_FDCWD, "/tmp/rm_ranc/sub/file", AT_FDCWD, "/tmp/rm_ranc/sub", 0);
    int re = r == 0 ? 0 : errno;
    char det[128];
    snprintf(det, sizeof(det), "capset=%d exchange_errno=%d plain_errno=%d", caps, xe, re);
    report_case("rename_file_onto_own_ancestor", caps == 0 && xe == EINVAL && re == ENOTEMPTY, det);
}

/* security.capability is removed by a write, whoever writes (another uid or
 * root), and by chown (file_remove_privs(), chown_common() ATTR_KILL_PRIV),
 * on tmpfs, which keeps its xattrs itself. */
struct rm_vfs_cap { uint32_t magic, plo, ilo, phi, ihi; };
static int rm_setcap(const char *p) {
    struct rm_vfs_cap c = { 0x02000000u | 1u /* REVISION_2 | EFFECTIVE */, 1u << CAP_SETUID, 0, 0, 0 };
    return setxattr(p, "security.capability", &c, sizeof(c), 0) == 0 ? 0 : errno;
}
static int rm_getcap(const char *p) {
    char b[64];
    ssize_t n = getxattr(p, "security.capability", b, sizeof(b));
    return n < 0 ? -errno : (int)n;
}
static void case_killpriv_write_and_chown(void) {
    const char *f = "/tmp/rm_kp";
    close(open(f, O_CREAT | O_WRONLY, 0666));
    chmod(f, 0666);
    int s1 = rm_setcap(f);
    pid_t pid = fork();
    if (pid == 0) {
        if (syscall(SYS_setuid, 65534) != 0) _exit(1);
        int fd = open(f, O_WRONLY);
        if (fd < 0) _exit(2);
        if (write(fd, "x", 1) != 1) _exit(3);
        _exit(0);
    }
    int st = -1;
    waitpid(pid, &st, 0);
    int g1 = rm_getcap(f);
    int s2 = rm_setcap(f);
    int fd = open(f, O_WRONLY);
    int w2 = fd >= 0 ? (int)write(fd, "y", 1) : -1;
    if (fd >= 0) close(fd);
    int g2 = rm_getcap(f);
    int s3 = rm_setcap(f);
    int c3 = chown(f, 65534, -1) == 0 ? 0 : errno;
    int g3 = rm_getcap(f);
    char det[192];
    snprintf(det, sizeof(det), "set=%d/%d/%d nobody_write_status=%d get=%d root_write=%d get=%d chown=%d get=%d",
             s1, s2, s3, st, g1, w2, g2, c3, g3);
    report_case("killpriv_write_and_chown",
                s1 == 0 && s2 == 0 && s3 == 0 && WIFEXITED(st) && WEXITSTATUS(st) == 0 && g1 == -ENODATA &&
                w2 == 1 && g2 == -ENODATA && c3 == 0 && g3 == -ENODATA, det);
}

/* Securebits belong to the task (struct cred): a thread's PR_SET_SECUREBITS
 * does not change its process's other threads, and does not outlive it
 * (b85 kept them in the process: the bit stayed after the thread exited). */
static long rm_sb_seen[2];
static void *rm_sb_thread(void *arg) {
    (void)arg;
    rm_sb_seen[0] = prctl(PR_SET_SECUREBITS, 1 << 2 /* SECBIT_NO_SETUID_FIXUP */, 0, 0, 0);
    rm_sb_seen[1] = prctl(PR_GET_SECUREBITS, 0, 0, 0, 0);
    return NULL;
}
static void case_securebits_per_thread(void) {
    long before = prctl(PR_GET_SECUREBITS, 0, 0, 0, 0);
    pthread_t t;
    pthread_create(&t, NULL, rm_sb_thread, NULL);
    pthread_join(t, NULL);
    long after = prctl(PR_GET_SECUREBITS, 0, 0, 0, 0);
    char det[128];
    snprintf(det, sizeof(det), "before=%ld thread_set=%ld thread_get=%ld main_after=%ld",
             before, rm_sb_seen[0], rm_sb_seen[1], after);
    report_case("securebits_per_thread", before == 0 && rm_sb_seen[0] == 0 && rm_sb_seen[1] == 4 && after == 0, det);
}

/* linkat(fd, "", ..., AT_EMPTY_PATH) (Linux 6.10+, LOOKUP_LINKAT_EMPTY):
 * allowed when the caller's struct cred is the file's f_cred, or with
 * CAP_DAC_READ_SEARCH in f_cred's user namespace; else ENOENT. Stock 7.3:
 * a CLONE_THREAD sibling shares the cred; a capset() that changes nothing,
 * a forked child and a child in a new user namespace do not. */
static int rm_lk(int fd, const char *name) {
    unlink(name);
    int r = linkat(fd, "", AT_FDCWD, name, AT_EMPTY_PATH);
    int e = r == 0 ? 0 : errno;
    unlink(name);
    return e;
}
static int rm_lk_fd;
static int rm_lk_thr_res = -9;
static void *rm_lk_thr(void *a) { (void)a; rm_lk_thr_res = rm_lk(rm_lk_fd, "/tmp/rm_lk_thr"); return NULL; }
static int rm_lk_child(int userns) {
    int pfd[2];
    if (pipe(pfd)) return -99;
    pid_t c = fork();
    if (c == 0) {
        int r = (userns && syscall(SYS_unshare, CLONE_NEWUSER) != 0) ? -1000 - errno : rm_lk(rm_lk_fd, "/tmp/rm_lk_c");
        write(pfd[1], &r, sizeof r);
        _exit(0);
    }
    int r = -9;
    read(pfd[0], &r, sizeof r);
    waitpid(c, NULL, 0);
    close(pfd[0]);
    close(pfd[1]);
    return r;
}
static void case_linkat_empty_path_opener_creds(void) {
    close(open("/tmp/rm_lk_src", O_CREAT | O_WRONLY, 0644));
    int drop = drop_cap_effective(CAP_DAC_READ_SEARCH);
    rm_lk_fd = open("/tmp/rm_lk_src", O_RDONLY);
    int same = rm_lk(rm_lk_fd, "/tmp/rm_lk_a");
    pthread_t t;
    pthread_create(&t, NULL, rm_lk_thr, NULL);
    pthread_join(t, NULL);
    int noop = drop_cap_effective(CAP_DAC_READ_SEARCH); /* a commit that changes no value */
    int after_noop = rm_lk(rm_lk_fd, "/tmp/rm_lk_b");
    int forked = rm_lk_child(0);
    int userns = rm_lk_child(1);
    char det[200];
    snprintf(det, sizeof(det), "capset=%d/%d same_cred=%d clone_thread=%d after_noop_capset=%d forked=%d userns_child=%d",
             drop, noop, same, rm_lk_thr_res, after_noop, forked, userns);
    report_case("linkat_empty_path_opener_creds",
                drop == 0 && noop == 0 && same == 0 && rm_lk_thr_res == 0 && after_noop == ENOENT &&
                forked == ENOENT && userns == ENOENT, det);
}

/* setfsuid() from 0 drops CAP_FS_SET from the effective set and raises it
 * back from the permitted set: stock 7.3 drops 0x10800021f from a full set
 * (CHOWN, DAC_OVERRIDE, DAC_READ_SEARCH, FOWNER, FSETID, LINUX_IMMUTABLE,
 * MKNOD, MAC_OVERRIDE). */
static int rm_capeff(uint64_t *eff) {
    struct __user_cap_header_struct h = { _LINUX_CAPABILITY_VERSION_3, 0 };
    struct __user_cap_data_struct d[2];
    if (syscall(SYS_capget, &h, d) != 0) return -errno;
    *eff = d[0].effective | ((uint64_t)d[1].effective << 32);
    return 0;
}
static void case_setfsuid_drops_cap_fs_set(void) {
    uint64_t before = 0, mid = 0, after = 0;
    rm_capeff(&before);
    syscall(SYS_setfsuid, 1000);
    rm_capeff(&mid);
    syscall(SYS_setfsuid, 0);
    rm_capeff(&after);
    char det[160];
    snprintf(det, sizeof(det), "before=%llx after_fsuid_1000=%llx dropped=%llx after_fsuid_0=%llx",
             (unsigned long long)before, (unsigned long long)mid, (unsigned long long)(before & ~mid),
             (unsigned long long)after);
    report_case("setfsuid_drops_cap_fs_set",
                before == 0x1ffffffffffULL && (before & ~mid) == 0x10800021fULL && after == before, det);
}

/* pidfs_exit(): a thread pidfd of a thread that is not the leader keeps the
 * thread's exit record, so PIDFD_GET_INFO(PIDFD_INFO_EXIT) works on it after
 * the thread group is SIGKILLed and reaped (b86: ESRCH). */
static int rm_pf_pipe[2];
static void *rm_pf_thread(void *a) {
    (void)a;
    pid_t tid = (pid_t)syscall(SYS_gettid);
    write(rm_pf_pipe[1], &tid, sizeof tid);
    for (;;) pause();
    return NULL;
}
static void case_pidfd_thread_exit_record(void) {
    if (pipe(rm_pf_pipe)) { report_case("pidfd_thread_exit_record", 0, "pipe failed"); return; }
    pid_t c = fork();
    if (c == 0) {
        pthread_t th;
        pthread_create(&th, NULL, rm_pf_thread, NULL);
        for (;;) pause();
    }
    pid_t tid = 0;
    read(rm_pf_pipe[0], &tid, sizeof tid);
    int pfd = (int)syscall(SYS_pidfd_open, tid, 0x80 /* PIDFD_THREAD */);
    int perr = pfd < 0 ? errno : 0;
    kill(c, SIGKILL);
    waitpid(c, NULL, 0);
    struct { uint64_t mask, cgroupid; uint32_t ids[11]; int32_t exit_code; } info;
    memset(&info, 0, sizeof(info));
    info.mask = 4 | 8; /* PIDFD_INFO_CGROUPID | PIDFD_INFO_EXIT */
    int r = pfd >= 0 ? ioctl(pfd, 0xC040FF0Bu /* PIDFD_GET_INFO, 64 bytes */, &info) : -1;
    int e = r == 0 ? 0 : errno;
    char det[160];
    snprintf(det, sizeof(det), "open_errno=%d get_info=%d errno=%d mask=%llx exit_code=%x",
             perr, r, e, (unsigned long long)info.mask, (unsigned)info.exit_code);
    report_case("pidfd_thread_exit_record",
                pfd >= 0 && r == 0 && (info.mask & 8) && WIFSIGNALED(info.exit_code) && WTERMSIG(info.exit_code) == SIGKILL, det);
}

/* linkat(dirfd, name, ..., AT_EMPTY_PATH): do_linkat() sets
 * LOOKUP_LINKAT_EMPTY whenever the flag is given, and path_init() checks the
 * dirfd's f_cred for any relative name, not only "". Stock 7.3, dirfd opened
 * before a capset() commit: relative name ENOENT, absolute name and no flag
 * both link. */
static int rm_lk2(int dfd, const char *old, int flags, const char *name) {
    unlink(name);
    int r = linkat(dfd, old, AT_FDCWD, name, flags);
    int e = r == 0 ? 0 : errno;
    unlink(name);
    return e;
}
static void case_linkat_empty_path_flag_relative_name(void) {
    mkdir("/tmp/rm_lr_dir", 0755);
    close(open("/tmp/rm_lr_dir/f", O_CREAT | O_WRONLY, 0644));
    int drop = drop_cap_effective(CAP_DAC_READ_SEARCH);
    int dfd = open("/tmp/rm_lr_dir", O_RDONLY | O_DIRECTORY);
    int commit = drop_cap_effective(CAP_DAC_READ_SEARCH);
    int rel = rm_lk2(dfd, "f", AT_EMPTY_PATH, "/tmp/rm_lr_a");
    int abs_ = rm_lk2(dfd, "/tmp/rm_lr_dir/f", AT_EMPTY_PATH, "/tmp/rm_lr_b");
    int noflag = rm_lk2(dfd, "f", 0, "/tmp/rm_lr_c");
    int dfd2 = open("/tmp/rm_lr_dir", O_RDONLY | O_DIRECTORY); /* under the current cred */
    int same = rm_lk2(dfd2, "f", AT_EMPTY_PATH, "/tmp/rm_lr_d");
    char det[200];
    snprintf(det, sizeof(det), "capset=%d/%d relative_with_flag=%d absolute_with_flag=%d relative_no_flag=%d same_cred_relative_with_flag=%d",
             drop, commit, rel, abs_, noflag, same);
    report_case("linkat_empty_path_flag_relative_name",
                drop == 0 && commit == 0 && rel == ENOENT && abs_ == 0 && noflag == 0 && same == 0, det);
}

/* Each thread's credentials are its own struct cred (Linux compares f_cred
 * with current_cred()). Stock 7.3: a sibling that existed before the
 * leader's commit keeps the old cred (0) and the leader does not (ENOENT);
 * a thread made by a thread with its own cred shares it (0); a thread's own
 * commit makes a new one (ENOENT). */
static int rm_lt_go[2], rm_lt_done[2], rm_lt_fd, rm_lt_sib = -9;
static int rm_lt_fdn, rm_lt_child = -9, rm_lt_own = -9, rm_lt_commit = -9;
static void *rm_lt_sibling(void *a) {
    (void)a;
    char c;
    read(rm_lt_go[0], &c, 1);
    rm_lt_sib = rm_lk(rm_lt_fd, "/tmp/rm_lt_sib");
    write(rm_lt_done[1], "x", 1);
    return NULL;
}
static void *rm_lt_grandchild(void *a) { (void)a; rm_lt_child = rm_lk(rm_lt_fdn, "/tmp/rm_lt_gc"); return NULL; }
static void *rm_lt_nonleader(void *a) {
    (void)a;
    rm_lt_commit = drop_cap_effective(CAP_DAC_READ_SEARCH);
    rm_lt_fdn = open("/tmp/rm_lk_src", O_RDONLY);
    pthread_t g;
    pthread_create(&g, NULL, rm_lt_grandchild, NULL);
    pthread_join(g, NULL);
    int f3 = open("/tmp/rm_lk_src", O_RDONLY);
    drop_cap_effective(CAP_DAC_READ_SEARCH);
    rm_lt_own = rm_lk(f3, "/tmp/rm_lt_own");
    return NULL;
}
static void case_linkat_empty_path_thread_creds(void) {
    close(open("/tmp/rm_lk_src", O_CREAT | O_WRONLY, 0644));
    int drop = drop_cap_effective(CAP_DAC_READ_SEARCH);
    if (pipe(rm_lt_go) || pipe(rm_lt_done)) { report_case("linkat_empty_path_thread_creds", 0, "pipe failed"); return; }
    rm_lt_fd = open("/tmp/rm_lk_src", O_RDONLY);
    pthread_t s;
    pthread_create(&s, NULL, rm_lt_sibling, NULL);
    usleep(20000);
    drop_cap_effective(CAP_DAC_READ_SEARCH); /* the leader's commit */
    write(rm_lt_go[1], "x", 1);
    char c;
    read(rm_lt_done[0], &c, 1);
    pthread_join(s, NULL);
    int leader = rm_lk(rm_lt_fd, "/tmp/rm_lt_leader");
    pthread_t n;
    pthread_create(&n, NULL, rm_lt_nonleader, NULL);
    pthread_join(n, NULL);
    char det[200];
    snprintf(det, sizeof(det), "capset=%d/%d pinned_sibling=%d leader_after_commit=%d thread_of_nonleader=%d nonleader_after_own_commit=%d",
             drop, rm_lt_commit, rm_lt_sib, leader, rm_lt_child, rm_lt_own);
    report_case("linkat_empty_path_thread_creds",
                drop == 0 && rm_lt_commit == 0 && rm_lt_sib == 0 && leader == ENOENT && rm_lt_child == 0 &&
                rm_lt_own == ENOENT, det);
}

/* follow_dotdot(): ".." from a deleted directory reaches its old parent,
 * deleted too (the child dentry holds d_parent); other names in a dead
 * directory are ENOENT. gVisor UnlinkTest.ChdirProcSelfFdParentDeleted. */
static void case_dotdot_from_deleted_dir(void) {
    mkdir("/tmp/rm_dd", 0755);
    mkdir("/tmp/rm_dd/i", 0755);
    int fd = open("/tmp/rm_dd/i", O_RDONLY | O_DIRECTORY);
    int r1 = rmdir("/tmp/rm_dd/i") == 0 ? 0 : errno;
    int r2 = rmdir("/tmp/rm_dd") == 0 ? 0 : errno;
    char p[64];
    snprintf(p, sizeof(p), "/proc/self/fd/%d/..", fd);
    int cd = chdir(p) == 0 ? 0 : errno;
    struct stat st;
    int nl = stat(".", &st) == 0 ? (int)st.st_nlink : -errno;
    int in_dead = openat(fd, "x", O_RDONLY) >= 0 ? 0 : errno;
    chdir("/");
    close(fd);
    char det[160];
    snprintf(det, sizeof(det), "fd=%d rmdir=%d/%d chdir_dotdot=%d dot_nlink=%d lookup_in_dead_dir=%d",
             fd, r1, r2, cd, nl, in_dead);
    report_case("dotdot_from_deleted_dir", fd >= 0 && r1 == 0 && r2 == 0 && cd == 0 && nl == 0 && in_dead == ENOENT, det);
}

/* pick_link() touches the link's atime (relatime: atime <= mtime), without
 * a ctime change. gVisor SymlinkTest.FollowUpdatesATime. */
static void case_symlink_follow_updates_atime(void) {
    unlink("/tmp/rm_sa_l");
    close(open("/tmp/rm_sa_f", O_CREAT | O_WRONLY, 0644));
    int sl = symlink("/tmp/rm_sa_f", "/tmp/rm_sa_l") == 0 ? 0 : errno;
    struct timespec ts[2] = { { 1000, 0 }, { 1000, 0 } };
    int ut = utimensat(AT_FDCWD, "/tmp/rm_sa_l", ts, AT_SYMLINK_NOFOLLOW) == 0 ? 0 : errno;
    struct stat a, b;
    memset(&a, 0, sizeof(a));
    memset(&b, 0, sizeof(b));
    lstat("/tmp/rm_sa_l", &a);
    int fd = open("/tmp/rm_sa_l", O_RDONLY);
    if (fd >= 0) close(fd);
    lstat("/tmp/rm_sa_l", &b);
    int ctime_same = a.st_ctim.tv_sec == b.st_ctim.tv_sec && a.st_ctim.tv_nsec == b.st_ctim.tv_nsec;
    char det[160];
    snprintf(det, sizeof(det), "symlink=%d utimensat=%d open_fd=%d atime_before=%ld atime_after=%ld ctime_same=%d",
             sl, ut, fd, (long)a.st_atime, (long)b.st_atime, ctime_same);
    report_case("symlink_follow_updates_atime",
                sl == 0 && ut == 0 && fd >= 0 && a.st_atime == 1000 && b.st_atime > 1000 && ctime_same, det);
}

/* A shared anonymous mapping grown by mremap past its shmem object: the
 * old pages keep their data, the new one is SIGBUS (shmem_fault() past
 * i_size), read-write or read-only. gVisor MremapDeathTest.SharedAnon. */
static int rm_mr_ro(long pg) {
    pid_t c = fork();
    if (c == 0) {
        char *m = mmap(NULL, 2 * pg, PROT_READ, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        if (m == MAP_FAILED) _exit(9);
        char *n = mremap(m, 2 * pg, 3 * pg, MREMAP_MAYMOVE);
        if (n == MAP_FAILED) _exit(11);
        if (n[0] != 0 || n[pg] != 0) _exit(12);
        volatile char x = n[2 * pg];
        (void)x;
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    return st;
}
static void case_mremap_shared_anon_sigbus(void) {
    long pg = sysconf(_SC_PAGESIZE);
    int ro = rm_mr_ro(pg);
    pid_t c = fork();
    if (c == 0) {
        char *res = mmap(NULL, 4 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        char *m = mmap(res, 2 * pg, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
        if (m == MAP_FAILED) _exit(9);
        memset(m, 'a', pg);
        memset(m + pg, 'b', pg);
        if (mremap(m, 2 * pg, pg, 0) != m) _exit(10);
        char *n = mremap(m, pg, 3 * pg, MREMAP_MAYMOVE | MREMAP_FIXED, m + pg);
        if (n != m + pg) _exit(11);
        if (n[0] != 'a' || n[pg] != 'b') _exit(12);
        volatile char x = n[2 * pg];
        (void)x;
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    char det[128];
    snprintf(det, sizeof(det), "rw_child_status=0x%x ro_child_status=0x%x (exit 9-12: mmap, mremap or data; SIGBUS=%d expected)",
             st, ro, SIGBUS);
    report_case("mremap_shared_anon_sigbus",
                WIFSIGNALED(st) && WTERMSIG(st) == SIGBUS && WIFSIGNALED(ro) && WTERMSIG(ro) == SIGBUS, det);
}

/* seccomp state is per thread (struct seccomp in task_struct). Stock 7.3:
 * a filter without TSYNC leaves a sibling unfiltered; TSYNC filters a
 * sibling that existed before; TSYNC with a sibling running its own
 * (diverged) filter returns that sibling's tid, or ESRCH with
 * SECCOMP_FILTER_FLAG_TSYNC_ESRCH, and changes nothing; a thread or a
 * child made by a filtered thread is filtered. The filters return
 * ERRNO(EXDEV) for getppid(). */
static int rm_ts_getppid_errno(void) {
    long r = syscall(SYS_getppid);
    return r >= 0 ? 0 : errno;
}
static int rm_ts_install(unsigned flags, int nr, int err) {
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (unsigned)nr, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (unsigned)err),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = { .len = 4, .filter = f };
    long r = syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, flags, &prog);
    return r < 0 ? -errno : (int)r;
}
struct rm_ts_sib {
    int go[2], ready[2];
    int diverge;
    volatile pid_t tid;
    int seen;
};
static void *rm_ts_sibling(void *a) {
    struct rm_ts_sib *s = a;
    s->tid = (pid_t)syscall(SYS_gettid);
    if (s->diverge) rm_ts_install(0, SYS_getuid, EXDEV);
    write(s->ready[1], "x", 1);
    char c;
    read(s->go[0], &c, 1);
    s->seen = rm_ts_getppid_errno();
    return NULL;
}
static void rm_ts_start(struct rm_ts_sib *s, pthread_t *t, int diverge) {
    memset(s, 0, sizeof(*s));
    pipe(s->go);
    pipe(s->ready);
    s->diverge = diverge;
    pthread_create(t, NULL, rm_ts_sibling, s);
    char c;
    read(s->ready[0], &c, 1);
}
static void rm_ts_finish(struct rm_ts_sib *s, pthread_t t) {
    write(s->go[1], "x", 1);
    pthread_join(t, NULL);
}
static int rm_ts_thr_res = -9;
static void *rm_ts_thr(void *a) { (void)a; rm_ts_thr_res = rm_ts_getppid_errno(); return NULL; }
static int rm_ts_nl_thread = -9, rm_ts_nl_child = -9, rm_ts_nl_install = -9;
static void *rm_ts_nonleader(void *a) {
    (void)a;
    rm_ts_nl_install = rm_ts_install(0, SYS_getppid, EXDEV);
    pthread_t t;
    pthread_create(&t, NULL, rm_ts_thr, NULL);
    pthread_join(t, NULL);
    rm_ts_nl_thread = rm_ts_thr_res;
    pid_t c = fork();
    if (c == 0) _exit(rm_ts_getppid_errno());
    int st = 0;
    waitpid(c, &st, 0);
    rm_ts_nl_child = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    return NULL;
}
/* seccomp survives exec, from the leader and from a non-leader (which
 * becomes the leader): the exec'd image sees getppid() filtered. */
static void *rm_ts_exec_thr(void *a) {
    (void)a;
    rm_ts_install(0, SYS_getppid, EXDEV);
    char *av[] = { "test_remediation", "--seccomp-exec-child", NULL };
    execv("/proc/self/exe", av);
    _exit(99);
    return NULL;
}
static int rm_ts_exec(int from_thread) {
    pid_t c = fork();
    if (c == 0) {
        if (from_thread) {
            pthread_t t;
            pthread_create(&t, NULL, rm_ts_exec_thr, NULL);
            pthread_join(t, NULL);
            _exit(98);
        }
        rm_ts_install(0, SYS_getppid, EXDEV);
        char *av[] = { "test_remediation", "--seccomp-exec-child", NULL };
        execv("/proc/self/exe", av);
        _exit(99);
    }
    int st = 0;
    waitpid(c, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : -WTERMSIG(st);
}
static void case_seccomp_filters_per_thread(void) {
    int nnp = prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    /* 1: no TSYNC leaves a sibling unfiltered (run in a child: filters stay) */
    int plain_sib = -9, plain_self = -9;
    {
        int pfd[2];
        pipe(pfd);
        pid_t c = fork();
        if (c == 0) {
            struct rm_ts_sib s;
            pthread_t t;
            rm_ts_start(&s, &t, 0);
            rm_ts_install(0, SYS_getppid, EXDEV);
            int me = rm_ts_getppid_errno();
            rm_ts_finish(&s, t);
            int out[2] = { s.seen, me };
            write(pfd[1], out, sizeof out);
            _exit(0);
        }
        int in[2] = { -9, -9 };
        read(pfd[0], in, sizeof in);
        waitpid(c, NULL, 0);
        plain_sib = in[0];
        plain_self = in[1];
    }
    /* 2: TSYNC filters a sibling that existed before */
    int tsync_ret = -9, tsync_sib = -9;
    {
        int pfd[2];
        pipe(pfd);
        pid_t c = fork();
        if (c == 0) {
            struct rm_ts_sib s;
            pthread_t t;
            rm_ts_start(&s, &t, 0);
            int r = rm_ts_install(SECCOMP_FILTER_FLAG_TSYNC, SYS_getppid, EXDEV);
            rm_ts_finish(&s, t);
            int out[2] = { r, s.seen };
            write(pfd[1], out, sizeof out);
            _exit(0);
        }
        int in[2] = { -9, -9 };
        read(pfd[0], in, sizeof in);
        waitpid(c, NULL, 0);
        tsync_ret = in[0];
        tsync_sib = in[1];
    }
    /* 3: a diverged sibling blocks TSYNC: its tid, or ESRCH; nothing changes */
    int div_ret = -9, div_tid_ok = 0, div_esrch = -9, div_self = -9;
    {
        int pfd[2];
        pipe(pfd);
        pid_t c = fork();
        if (c == 0) {
            struct rm_ts_sib s;
            pthread_t t;
            rm_ts_start(&s, &t, 1);
            int r = rm_ts_install(SECCOMP_FILTER_FLAG_TSYNC, SYS_getppid, EXDEV);
            int r2 = rm_ts_install(SECCOMP_FILTER_FLAG_TSYNC | SECCOMP_FILTER_FLAG_TSYNC_ESRCH, SYS_getppid, EXDEV);
            int me = rm_ts_getppid_errno();
            rm_ts_finish(&s, t);
            int out[4] = { r, r == s.tid, r2, me };
            write(pfd[1], out, sizeof out);
            _exit(0);
        }
        int in[4] = { -9, 0, -9, -9 };
        read(pfd[0], in, sizeof in);
        waitpid(c, NULL, 0);
        div_ret = in[0];
        div_tid_ok = in[1];
        div_esrch = in[2];
        div_self = in[3];
    }
    /* 4: a thread and a child made by a filtered non-leader are filtered */
    {
        pid_t c = fork();
        if (c == 0) {
            pthread_t n;
            pthread_create(&n, NULL, rm_ts_nonleader, NULL);
            pthread_join(n, NULL);
            int leader = rm_ts_getppid_errno();
            _exit(((rm_ts_nl_install == 0) << 0) | ((rm_ts_nl_thread == EXDEV) << 1) | ((rm_ts_nl_child == EXDEV) << 2) |
                  ((leader == 0) << 3));
        }
        int st = 0;
        waitpid(c, &st, 0);
        rm_ts_nl_child = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    }
    int exec_leader = rm_ts_exec(0);
    int exec_thread = rm_ts_exec(1);
    char det[340];
    snprintf(det, sizeof(det),
             "nnp=%d plain:self=%d sibling=%d tsync:ret=%d sibling=%d diverged:ret=%d is_sibling_tid=%d esrch_flag=%d self_after=%d nonleader_bits=0x%x exec_from_leader=%d exec_from_thread=%d",
             nnp, plain_self, plain_sib, tsync_ret, tsync_sib, div_ret, div_tid_ok, div_esrch, div_self, rm_ts_nl_child,
             exec_leader, exec_thread);
    report_case("seccomp_filters_per_thread",
                nnp == 0 && plain_self == EXDEV && plain_sib == 0 && tsync_ret == 0 && tsync_sib == EXDEV &&
                div_ret > 0 && div_tid_ok && div_esrch == -ESRCH && div_self == 0 && rm_ts_nl_child == 0xf &&
                exec_leader == EXDEV && exec_thread == EXDEV, det);
}

/* seccomp_notify_addfd() with SECCOMP_ADDFD_FLAG_SEND: the tracee installs
 * the fd and returns it from the trapped syscall; a signal to the supervisor
 * before the tracee takes the request withdraws it, so the ioctl is EINTR
 * and a retry succeeds. kselftest user_notification_addfd_send_interrupted
 * (supervisor SCHED_FIFO 99, signal helper SCHED_FIFO 50, tracee SCHED_IDLE,
 * one CPU). */
static void rm_af_usr1(int s) { (void)s; }
static int rm_af_listener(void) {
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_getppid, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_USER_NOTIF),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog p = { .len = 4, .filter = f };
    return syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_NEW_LISTENER, &p);
}
/* one run in a child; writes "first errno retry tracee" to fd w */
static void rm_af_run(int w) {
    pid_t me = getpid();
    int cpu = sched_getcpu();
    if (cpu >= 0) {
        cpu_set_t s;
        CPU_ZERO(&s);
        CPU_SET(cpu, &s);
        sched_setaffinity(0, sizeof(s), &s);
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = rm_af_usr1;
    sigaction(SIGUSR1, &sa, NULL);
    int memfd = memfd_create("rm_af", 0);
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    int l = rm_af_listener();
    pid_t t = fork();
    if (t == 0) {
        long r = syscall(SYS_getppid);
        _exit(r != 42 ? 1 : fcntl(42, F_GETFD) < 0 ? 2 : 0);
    }
    struct seccomp_notif req;
    memset(&req, 0, sizeof(req));
    long r1 = -2, r2 = -2;
    int e1 = 0, e2 = 0, st = -1;
    if (l >= 0 && ioctl(l, SECCOMP_IOCTL_NOTIF_RECV, &req) == 0) {
        struct sched_param z = { 0 }, hi = { 99 }, mid = { 50 };
        sched_setscheduler(t, SCHED_IDLE, &z);
        sched_setscheduler(0, SCHED_FIFO, &hi);
        struct seccomp_notif_addfd a = { .id = req.id, .flags = SECCOMP_ADDFD_FLAG_SETFD | SECCOMP_ADDFD_FLAG_SEND,
                                         .srcfd = memfd, .newfd = 42, .newfd_flags = O_CLOEXEC };
        pid_t sg = fork();
        if (sg == 0) {
            if (sched_setscheduler(0, SCHED_FIFO, &mid) != 0) _exit(1);
            kill(me, SIGUSR1);
            _exit(0);
        }
        r1 = ioctl(l, SECCOMP_IOCTL_NOTIF_ADDFD, &a);
        e1 = r1 < 0 ? errno : 0;
        sched_setscheduler(0, SCHED_OTHER, &z);
        sched_setscheduler(t, SCHED_OTHER, &z);
        waitpid(sg, NULL, 0);
        struct timespec d = { 0, 15000000 };
        nanosleep(&d, NULL);
        r2 = ioctl(l, SECCOMP_IOCTL_NOTIF_ADDFD, &a);
        e2 = r2 < 0 ? errno : 0;
    }
    waitpid(t, &st, 0);
    char b[96];
    int n = snprintf(b, sizeof(b), "%ld %d %ld %d %d", r1, e1, r2, e2, st);
    if (write(w, b, n) < 0) { }
    _exit(0);
}
static void case_seccomp_addfd_send_interrupted(void) {
    char det[300];
    int off = 0, ok = 1;
    for (int i = 0; i < 3; i++) {
        int pp[2];
        if (pipe(pp) != 0) { report_case("seccomp_addfd_send_interrupted", 0, "pipe"); return; }
        pid_t c = fork();
        if (c == 0) { close(pp[0]); rm_af_run(pp[1]); }
        close(pp[1]);
        char b[96] = { 0 };
        ssize_t n = read(pp[0], b, sizeof(b) - 1);
        close(pp[0]);
        waitpid(c, NULL, 0);
        long r1 = -9, r2 = -9;
        int e1 = -1, e2 = -1, st = -1;
        if (n <= 0 || sscanf(b, "%ld %d %ld %d %d", &r1, &e1, &r2, &e2, &st) != 5) ok = 0;
        if (!(r1 == -1 && e1 == EINTR && r2 == 42 && st == 0)) ok = 0;
        off += snprintf(det + off, sizeof(det) - off, "run%d:first=%ld/%d retry=%ld/%d tracee=0x%x ", i, r1, e1, r2, e2, st);
    }
    report_case("seccomp_addfd_send_interrupted", ok, det);
}

/* Batch 26: open_tree(pidfd, OPEN_TREE_CLONE) mounts the pidfd's pidfs inode,
 * move_mount() puts it on a file, and opening the file gives a pidfd for the
 * same task: same st_dev/st_ino, mode 0700, FS_IOC_GETVERSION 0, and it can
 * signal. The mount holds the task: after the task is reaped the open still
 * works and the new pidfd reports ESRCH (kselftest pidfd_bind_mount). */
static void case_pidfd_bind_mount(void) {
    char det[320];
    if (unshare(CLONE_NEWNS) != 0 || mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL) != 0) {
        snprintf(det, sizeof(det), "unshare/make-private errno=%d", errno);
        report_case("pidfd_bind_mount", 0, det);
        return;
    }
    char tmpl[] = "/tmp/rm_pidfd_bind_XXXXXX";
    int ft = mkstemp(tmpl);
    int pfd = (int)syscall(SYS_pidfd_open, getpid(), 0);
    struct stat st1, st2, st3;
    memset(&st1, 0, sizeof(st1)); memset(&st2, 0, sizeof(st2)); memset(&st3, 0, sizeof(st3));
    int gen1 = -1, gen2 = -1;
    fstat(pfd, &st1);
    ioctl(pfd, 0x80087601 /* FS_IOC_GETVERSION */, &gen1);
    int t = (int)syscall(SYS_open_tree, pfd, "", 1 /* OPEN_TREE_CLONE */ | O_CLOEXEC | AT_EMPTY_PATH);
    int te = t < 0 ? errno : 0;
    int mv = t < 0 ? -1 : (int)syscall(SYS_move_mount, t, "", ft, "", 0x4 | 0x40 /* F/T_EMPTY_PATH */);
    int mve = mv < 0 ? errno : 0;
    int o = mv == 0 ? openat(-EBADF, tmpl, O_RDONLY | O_NOCTTY | O_CLOEXEC) : -1;
    int oe = o < 0 ? errno : 0;
    int fs2 = t >= 0 ? fstat(t, &st2) : -1;
    int fs3 = o >= 0 ? fstat(o, &st3) : -1;
    int g2 = o >= 0 ? ioctl(o, 0x80087601, &gen2) : -1;
    int sig = o >= 0 ? (int)syscall(SYS_pidfd_send_signal, o, 0, NULL, 0) : -1;
    if (o >= 0) close(o);
    if (t >= 0) close(t);
    int um = mv == 0 ? (umount2(tmpl, 0) == 0 ? 0 : errno) : -1;
    unlink(tmpl);
    int live_ok = t >= 0 && mv == 0 && o >= 0 && fs2 == 0 && fs3 == 0 && g2 == 0 && gen2 == gen1 && gen1 == 0 &&
                  st2.st_dev == st1.st_dev && st2.st_ino == st1.st_ino &&
                  st3.st_dev == st1.st_dev && st3.st_ino == st1.st_ino &&
                  st1.st_mode == 0700 && st3.st_mode == 0700 && sig == 0 && um == 0;
    /* a child reaped while the mount holds its inode */
    char tmpl2[] = "/tmp/rm_pidfd_dead_XXXXXX";
    int ft2 = mkstemp(tmpl2);
    pid_t c = fork();
    if (c == 0) { pause(); _exit(0); }
    int cfd = (int)syscall(SYS_pidfd_open, c, 0);
    int t2 = (int)syscall(SYS_open_tree, cfd, "", 1 | O_CLOEXEC | AT_EMPTY_PATH);
    int mv2 = t2 < 0 ? -1 : (int)syscall(SYS_move_mount, t2, "", ft2, "", 0x4 | 0x40);
    if (t2 >= 0) close(t2);
    close(cfd);
    kill(c, SIGKILL);
    waitpid(c, NULL, 0);
    int o2 = mv2 == 0 ? open(tmpl2, O_RDONLY | O_CLOEXEC) : -1;
    int o2e = o2 < 0 ? errno : 0;
    int sig2 = o2 >= 0 ? (int)syscall(SYS_pidfd_send_signal, o2, 0, NULL, 0) : -1;
    int sig2e = sig2 < 0 ? errno : 0;
    if (o2 >= 0) close(o2);
    if (mv2 == 0) umount2(tmpl2, 0);
    unlink(tmpl2);
    int dead_ok = mv2 == 0 && o2 >= 0 && sig2 == -1 && sig2e == ESRCH;
    snprintf(det, sizeof(det),
             "tree=%d/%d move=%d/%d open=%d/%d gen=%d,%d:%d mode=%o,%o same_tree=%d same_open=%d signal0=%d umount=%d "
             "reaped: move=%d open=%d/%d signal0=%d/%d",
             t >= 0, te, mv, mve, o >= 0, oe, gen1, g2, gen2, (unsigned)st1.st_mode, (unsigned)st3.st_mode,
             fs2 == 0 && st2.st_dev == st1.st_dev && st2.st_ino == st1.st_ino,
             fs3 == 0 && st3.st_dev == st1.st_dev && st3.st_ino == st1.st_ino, sig, um,
             mv2, o2 >= 0, o2e, sig2, sig2e);
    report_case("pidfd_bind_mount", live_ok && dead_ok, det);
}

/* Batch 25: root can raise fs.nr_open past its 1,048,576 default up to
 * sysctl_nr_open_max (2,147,483,584), and descriptors follow it.
 * gVisor RlimitTest.DupLimitedByNROpenSysctl and kselftest unshare_EMFILE. */
static int rm_nro_write(int v) {
    char b[32];
    snprintf(b, sizeof(b), "%d\n", v);
    return write_str_file("/proc/sys/fs/nr_open", b);
}
static void *rm_nro_park(void *arg) {
    int *stop = (int *)arg;
    while (!__atomic_load_n(stop, __ATOMIC_ACQUIRE)) usleep(1000);
    return NULL;
}
static void case_nr_open_raised(void) {
    char det[320];
    const int base = 1048576;
    /* the sysctl's range: BITS_PER_LONG .. INT_MAX & -64 */
    int lo = rm_nro_write(63), hi = rm_nro_write(2147483584), over = rm_nro_write(2147483585);
    int r0 = rm_nro_write(base);
    /* gVisor: nr_open 2^22 */
    int w = rm_nro_write(1 << 22);
    struct rlimit rl = { (rlim_t)(1 << 22) + 1, (rlim_t)(1 << 22) + 1 };
    int sr1 = setrlimit(RLIMIT_NOFILE, &rl) == 0 ? 0 : errno;
    rl.rlim_cur = rl.rlim_max = 1 << 22;
    int sr2 = setrlimit(RLIMIT_NOFILE, &rl) == 0 ? 0 : errno;
    int d1 = dup3(2, 1 << 22, 0) >= 0 ? 0 : errno;
    int d2 = dup3(2, (1 << 22) - 1, 0);
    int d2e = d2 >= 0 ? 0 : errno;
    if (d2 >= 0) close(d2);
    /* kselftest: a descriptor past the old limit, then a shared table that
     * cannot be copied once nr_open is lowered */
    int w2 = rm_nro_write(base + 1024);
    rl.rlim_cur = rl.rlim_max = base + 1024;
    int sr3 = setrlimit(RLIMIT_NOFILE, &rl) == 0 ? 0 : errno;
    int d3 = dup2(2, base + 64);
    int d3e = d3 >= 0 ? 0 : errno;
    int stop = 0;
    pthread_t th;
    int pc = pthread_create(&th, NULL, rm_nro_park, &stop);
    int w3 = rm_nro_write(base);
    int un = unshare(CLONE_FILES) == 0 ? 0 : errno;
    __atomic_store_n(&stop, 1, __ATOMIC_RELEASE);
    if (pc == 0) pthread_join(th, NULL);
    if (d3 >= 0) close(d3);
    rm_nro_write(base);
    snprintf(det, sizeof(det),
             "sysctl 63=%d max=%d max+1=%d restore=%d | 2^22: write=%d rlimit+1=%d rlimit=%d dup3(2^22)=%d dup3(2^22-1)=%d | "
             "write=%d rlimit=%d dup2(%d)=%d thread=%d lower=%d unshare=%d",
             lo, hi, over, r0, w, sr1, sr2, d1, d2e, w2, sr3, base + 64, d3e, pc, w3, un);
    int ok = lo == -EINVAL && hi == 0 && over == -EINVAL && r0 == 0 &&
             w == 0 && sr1 == EPERM && sr2 == 0 && d1 == EBADF && d2e == 0 &&
             w2 == 0 && sr3 == 0 && d3e == 0 && pc == 0 && w3 == 0 && un == EMFILE;
    report_case("nr_open_raised", ok, det);
}

/* Batch 25: ppoll() sets the caller's signal mask for the call and puts it
 * back on every return, including EFAULT from an unreadable pollfd array
 * (Linux restores it in poll_select_finish()). */
static void case_ppoll_efault_restores_sigmask(void) {
    char det[200];
    sigset_t none, during, after;
    sigemptyset(&none);
    sigprocmask(SIG_SETMASK, &none, NULL);
    sigemptyset(&during);
    sigaddset(&during, SIGUSR1);
    void *pg = mmap(NULL, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    struct timespec ts0 = { 0, 0 };
    /* 100 entries: past the 64-entry path that copies onto the stack */
    int r = (int)syscall(SYS_ppoll, pg, 100, &ts0, &during, 8);
    int e = r < 0 ? errno : 0;
    sigprocmask(SIG_SETMASK, NULL, &after);
    int still = sigismember(&after, SIGUSR1);
    munmap(pg, 4096);
    snprintf(det, sizeof(det), "ppoll=%d errno=%d SIGUSR1_blocked_after=%d", r, e, still);
    report_case("ppoll_efault_restores_sigmask", r == -1 && e == EFAULT && still == 0, det);
}

/* Batch 27: /proc/self/fd/N of a file is its resolved path, also for a name
 * relative to the working directory or reached through a symlink, as on
 * Linux (d_path of the opened file). */
static void rm_fdp_check(const char *label, int fd, const char *want, int *pass, char *detail, size_t cap, size_t *dl) {
    char p[64], got[300] = { 0 };
    if (fd < 0) {
        snprintf(got, sizeof(got), "open errno=%d", errno);
    } else {
        snprintf(p, sizeof(p), "/proc/self/fd/%d", fd);
        if (readlink(p, got, sizeof(got) - 1) < 0) snprintf(got, sizeof(got), "readlink errno=%d", errno);
        close(fd);
    }
    if (strcmp(got, want) != 0) {
        *pass = 0;
        if (*dl < cap) *dl += snprintf(detail + *dl, cap - *dl, "%s=%s ", label, got);
    }
}

static void case_fd_path_resolved(void) {
    char self[256] = { 0 }, detail[1200] = { 0 };
    size_t dl = 0;
    int pass = 1;
    if (readlink("/proc/self/exe", self, sizeof(self) - 1) < 0) {
        report_case("fd_path_resolved", 0, "readlink /proc/self/exe failed");
        return;
    }
    mkdir("/tmp", 0777);
    mkdir("/tmp/rm_fdp", 0755);
    mkdir("/tmp/rm_fdp/real", 0755);
    unlink("/tmp/rm_fdp/dl");
    unlink("/tmp/rm_fdp/link");
    unlink("/tmp/rm_fdp/real/g");
    unlink("/tmp/rm_fdp/real/h");
    int fc = open("/tmp/rm_fdp/real/f", O_CREAT | O_WRONLY, 0644);
    if (fc < 0 || symlink("real", "/tmp/rm_fdp/dl") || symlink(self, "/tmp/rm_fdp/link") || chdir("/tmp/rm_fdp/real")) {
        report_case("fd_path_resolved", 0, "setup failed");
        return;
    }
    close(fc);
    rm_fdp_check("cwd_relative", open("f", O_RDONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
    rm_fdp_check("cwd_relative_wronly", open("f", O_WRONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
    rm_fdp_check("cwd_relative_creat", open("g", O_CREAT | O_WRONLY, 0644), "/tmp/rm_fdp/real/g", &pass, detail, sizeof(detail), &dl);
    int d = open("/tmp/rm_fdp", O_RDONLY | O_DIRECTORY);
    rm_fdp_check("dirfd_relative", openat(d, "real/f", O_RDONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
    rm_fdp_check("dirfd_symlinked_dir", openat(d, "dl/f", O_RDONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
    if (d >= 0) close(d);
    rm_fdp_check("creat_symlinked_dir", open("/tmp/rm_fdp/dl/h", O_CREAT | O_WRONLY, 0644), "/tmp/rm_fdp/real/h", &pass, detail, sizeof(detail), &dl);
    rm_fdp_check("abs_symlink", open("/tmp/rm_fdp/link", O_RDONLY), self, &pass, detail, sizeof(detail), &dl);
    rm_fdp_check("abs_double_slash", open("/tmp//rm_fdp/real/f", O_RDONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
    if (chdir("/tmp/rm_fdp/dl") == 0)
        rm_fdp_check("cwd_via_symlink", open("f", O_RDONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
    if (chdir("/tmp/rm_fdp") == 0)
        rm_fdp_check("relative_symlink", open("link", O_RDONLY), self, &pass, detail, sizeof(detail), &dl);
    /* /proc/self is a symlink too, and a symlink followed before a mount is
     * crossed counts like any other. */
    char want[64];
    snprintf(want, sizeof(want), "/proc/%d/stat", (int)getpid());
    rm_fdp_check("proc_self", open("/proc/self/stat", O_RDONLY), want, &pass, detail, sizeof(detail), &dl);
    if (chdir("/proc") == 0)
        rm_fdp_check("proc_self_relative", open("self/stat", O_RDONLY), want, &pass, detail, sizeof(detail), &dl);
    unlink("/rm_fdp_proc");
    unlink("/rm_fdp_dot");
    if (symlink("proc", "/rm_fdp_proc") == 0 && symlink(".", "/rm_fdp_dot") == 0) {
        rm_fdp_check("symlink_to_mount", open("/rm_fdp_proc/version", O_RDONLY), "/proc/version", &pass, detail, sizeof(detail), &dl);
        rm_fdp_check("symlink_before_mount", open("/rm_fdp_dot/proc/version", O_RDONLY), "/proc/version", &pass, detail, sizeof(detail), &dl);
        rm_fdp_check("symlink_then_self", open("/rm_fdp_proc/self/stat", O_RDONLY), want, &pass, detail, sizeof(detail), &dl);
        /* the name is not taken for the mount: a new target counts */
        unlink("/rm_fdp_proc");
        if (symlink("tmp", "/rm_fdp_proc") == 0)
            rm_fdp_check("symlink_retargeted", open("/rm_fdp_proc/rm_fdp/real/f", O_RDONLY), "/tmp/rm_fdp/real/f", &pass, detail, sizeof(detail), &dl);
        unlink("/rm_fdp_proc");
        int gone = open("/rm_fdp_proc/version", O_RDONLY);
        rm_fdp_check("symlink_removed", gone >= 0 ? gone : open("/dev/null", O_RDONLY), "/dev/null", &pass, detail, sizeof(detail), &dl);
    }
    unlink("/rm_fdp_proc");
    unlink("/rm_fdp_dot");
    report_case("fd_path_resolved", pass, dl ? detail : "17 opens, each resolved");
}

/* Batch 28: the names execve gives a new image. comm, AT_EXECFN and a
 * script's argv come from the name passed (or /dev/fd/N[/name]);
 * /proc/self/exe is the resolved file. A child run with RM_EXEC_FD set
 * reports what it got (rm_exec_report). */
static int rm_exec_report(int argc, char **argv) {
    int fd = atoi(getenv("RM_EXEC_FD"));
    char out[1024], comm[32] = { 0 }, exe[256] = { 0 };
    int cfd = open("/proc/self/comm", O_RDONLY);
    if (cfd >= 0) {
        if (read(cfd, comm, sizeof(comm) - 1) < 0) comm[0] = 0;
        close(cfd);
    }
    comm[strcspn(comm, "\n")] = 0;
    if (readlink("/proc/self/exe", exe, sizeof(exe) - 1) < 0) snprintf(exe, sizeof(exe), "errno%d", errno);
    const char *fn = (const char *)getauxval(AT_EXECFN);
    int n = snprintf(out, sizeof(out), "comm=%s execfn=%s exe=%s argv=", comm, fn ? fn : "(null)", exe);
    for (int i = 0; i < argc && n < (int)sizeof(out) - 64; i++)
        n += snprintf(out + n, sizeof(out) - n, "%s%s", i ? "," : "", argv[i]);
    return write(fd, out, strlen(out)) < 0 ? 2 : 0;
}

static void rm_exec_check(const char *label, int dirfd, const char *path, char *const *av, int flags, const char *cwd,
                          const char *want, int *pass, char *detail, size_t cap, size_t *dl) {
    char got[1024] = { 0 };
    int pp[2];
    if (pipe(pp)) {
        snprintf(got, sizeof(got), "pipe errno=%d", errno);
    } else {
        pid_t c = fork();
        if (c == 0) {
            close(pp[0]);
            if (cwd && chdir(cwd)) _exit(4);
            char e[32];
            snprintf(e, sizeof(e), "RM_EXEC_FD=%d", pp[1]);
            char *ev[] = { e, NULL };
            syscall(SYS_execveat, dirfd, path, av, ev, flags);
            dprintf(pp[1], "exec errno=%d", errno);
            _exit(3);
        }
        close(pp[1]);
        size_t t = 0;
        ssize_t r;
        while (t < sizeof(got) - 1 && (r = read(pp[0], got + t, sizeof(got) - 1 - t)) > 0) t += (size_t)r;
        got[t] = 0;
        close(pp[0]);
        waitpid(c, NULL, 0);
    }
    if (strcmp(got, want) != 0) {
        *pass = 0;
        if (*dl < cap) *dl += snprintf(detail + *dl, cap - *dl, "%s: [%s] want [%s]; ", label, got, want);
    }
}

static void case_exec_names(void) {
    char self[200] = { 0 }, self15[16], w[600], detail[2400] = { 0 };
    size_t dl = 0;
    int pass = 1;
    if (readlink("/proc/self/exe", self, sizeof(self) - 1) < 0) {
        report_case("exec_names", 0, "readlink /proc/self/exe failed");
        return;
    }
    const char *sb = strrchr(self, '/');
    snprintf(self15, sizeof(self15), "%s", sb ? sb + 1 : self);
    mkdir("/tmp", 0777);
    mkdir("/tmp/rm_exec", 0755);
    unlink("/tmp/rm_exec/link");
    unlink("/tmp/rm_exec/scr");
    unlink("/tmp/rm_exec/scr2");
    unlink("/tmp/rm_exec/sl");
    int ok = symlink(self, "/tmp/rm_exec/link") == 0 && symlink("scr", "/tmp/rm_exec/sl") == 0;
    int sf = open("/tmp/rm_exec/scr", O_WRONLY | O_CREAT | O_TRUNC, 0755);
    ok = ok && sf >= 0 && dprintf(sf, "#!/tmp/rm_exec/link -o\n") > 0;
    if (sf >= 0) close(sf);
    sf = open("/tmp/rm_exec/scr2", O_WRONLY | O_CREAT | O_TRUNC, 0755);
    ok = ok && sf >= 0 && dprintf(sf, "#!/tmp/rm_exec/scr\n") > 0;
    if (sf >= 0) close(sf);
    int dfd = open("/tmp/rm_exec", O_PATH | O_DIRECTORY);
    int ffd = open("/tmp/rm_exec/link", O_RDONLY);
    if (!ok || dfd < 0 || ffd < 0) {
        report_case("exec_names", 0, "setup failed");
        return;
    }
    char *a1[] = { "link", NULL };
    snprintf(w, sizeof(w), "comm=link execfn=/tmp/rm_exec/link exe=%s argv=link", self);
    rm_exec_check("abs_symlink", AT_FDCWD, "/tmp/rm_exec/link", a1, 0, NULL, w, &pass, detail, sizeof(detail), &dl);
    char *a2[] = { "x", NULL };
    snprintf(w, sizeof(w), "comm=link execfn=./link exe=%s argv=x", self);
    rm_exec_check("rel_symlink", AT_FDCWD, "./link", a2, 0, "/tmp/rm_exec", w, &pass, detail, sizeof(detail), &dl);
    char *a3[] = { "scr", "a", NULL };
    snprintf(w, sizeof(w), "comm=scr execfn=/tmp/rm_exec/scr exe=%s argv=/tmp/rm_exec/link,-o,/tmp/rm_exec/scr,a", self);
    rm_exec_check("abs_script", AT_FDCWD, "/tmp/rm_exec/scr", a3, 0, NULL, w, &pass, detail, sizeof(detail), &dl);
    char *a4[] = { "sl", NULL };
    snprintf(w, sizeof(w), "comm=sl execfn=./sl exe=%s argv=/tmp/rm_exec/link,-o,./sl", self);
    rm_exec_check("rel_symlinked_script", AT_FDCWD, "./sl", a4, 0, "/tmp/rm_exec", w, &pass, detail, sizeof(detail), &dl);
    char *a5[] = { "scr2", "b", NULL };
    snprintf(w, sizeof(w), "comm=scr2 execfn=/tmp/rm_exec/scr2 exe=%s argv=/tmp/rm_exec/link,-o,/tmp/rm_exec/scr,/tmp/rm_exec/scr2,b", self);
    rm_exec_check("nested_script", AT_FDCWD, "/tmp/rm_exec/scr2", a5, 0, NULL, w, &pass, detail, sizeof(detail), &dl);
    char *a6[] = { "l", NULL };
    snprintf(w, sizeof(w), "comm=link execfn=/dev/fd/%d/link exe=%s argv=l", dfd, self);
    rm_exec_check("dirfd_name", dfd, "link", a6, 0, NULL, w, &pass, detail, sizeof(detail), &dl);
    char *a7[] = { "e", NULL };
    snprintf(w, sizeof(w), "comm=%s execfn=/dev/fd/%d exe=%s argv=e", self15, ffd, self);
    rm_exec_check("empty_path", ffd, "", a7, AT_EMPTY_PATH, NULL, w, &pass, detail, sizeof(detail), &dl);
    char *a8[] = { "s", NULL };
    snprintf(w, sizeof(w), "comm=scr execfn=/dev/fd/%d/scr exe=%s argv=/tmp/rm_exec/link,-o,/dev/fd/%d/scr", dfd, self, dfd);
    rm_exec_check("dirfd_script", dfd, "scr", a8, 0, NULL, w, &pass, detail, sizeof(detail), &dl);
    report_case("exec_names", pass, dl ? detail : "8 execs, each name as on Linux");
}

/* Batch 30: the RLIMIT_NOFILE hard limit a process starts with is within
 * fs.nr_open, so setting the limits it already has succeeds (gVisor
 * RlimitTest.SetRlimitHigher, DupTest.Rlimit, SelectTest.SetrlimitCallNOFILE;
 * kselftest close_range_cloexec). */
static void case_nofile_hard_within_nr_open(void) {
    char det[200];
    struct rlimit rl = { 0, 0 };
    long nr_open = -1;
    FILE *f = fopen("/proc/sys/fs/nr_open", "r");
    if (f) {
        if (fscanf(f, "%ld", &nr_open) != 1) nr_open = -1;
        fclose(f);
    }
    int g = getrlimit(RLIMIT_NOFILE, &rl);
    int s = setrlimit(RLIMIT_NOFILE, &rl);
    int se = s ? errno : 0;
    snprintf(det, sizeof(det), "nr_open=%ld cur=%llu max=%llu setrlimit_same=%d/%d", nr_open,
             (unsigned long long)rl.rlim_cur, (unsigned long long)rl.rlim_max, s, se);
    report_case("nofile_hard_within_nr_open",
                g == 0 && nr_open > 0 && rl.rlim_max <= (rlim_t)nr_open && s == 0, det);
}

/* Batch 31: an absolute CLOCK_TAI sleep wakes at its time (kselftest
 * timers/nanosleep CLOCK_TAI). SIGALRM without SA_RESTART bounds a sleep that
 * never wakes, so the case reports instead of hanging. */
static void clock_tai_alarm(int s) { (void)s; }
static long long ts_ns(struct timespec t) { return (long long)t.tv_sec * 1000000000LL + t.tv_nsec; }
static void case_clock_tai_abs_sleep(void) {
    char det[240];
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = clock_tai_alarm;
    sigaction(SIGALRM, &sa, NULL);
    struct timespec t, m0, m1, tgt;
    long long slept[3];
    int rc[3];
    /* 0: 10 ms ahead, absolute; 1: 1 s in the past, absolute; 2: 10 ms, relative. */
    for (int i = 0; i < 3; i++) {
        alarm(2);
        clock_gettime(CLOCK_TAI, &t);
        long long target = ts_ns(t) + (i == 1 ? -1000000000LL : 10000000LL);
        tgt.tv_sec = target / 1000000000LL;
        tgt.tv_nsec = target % 1000000000LL;
        struct timespec rel = { 0, 10000000 };
        clock_gettime(CLOCK_MONOTONIC, &m0);
        rc[i] = i == 2 ? clock_nanosleep(CLOCK_TAI, 0, &rel, NULL)
                       : clock_nanosleep(CLOCK_TAI, TIMER_ABSTIME, &tgt, NULL);
        clock_gettime(CLOCK_MONOTONIC, &m1);
        alarm(0);
        slept[i] = (ts_ns(m1) - ts_ns(m0)) / 1000;
    }
    snprintf(det, sizeof(det), "abs+10ms rc=%d slept=%lldus | abs-1s rc=%d slept=%lldus | rel10ms rc=%d slept=%lldus",
             rc[0], slept[0], rc[1], slept[1], rc[2], slept[2]);
    report_case("clock_tai_abs_sleep",
                rc[0] == 0 && slept[0] >= 9000 && slept[0] < 1000000
                    && rc[1] == 0 && slept[1] < 1000000
                    && rc[2] == 0 && slept[2] >= 9000 && slept[2] < 1000000,
                det);
}
/* Batch 32: a tracer's wait() reports its tracee's exit, here a tracee that
 * is the tracer's parent, as in seccomp_bpf's TRACE_syscall fixture. */
static long long b32_now_ms(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000LL + t.tv_nsec / 1000000; }
static int b32_round(int kill_it, char *out, size_t outn) {
    int pf[2], rp[2];
    if (pipe(pf) || pipe(rp)) { snprintf(out, outn, "pipe"); return 0; }
    pid_t top = fork();
    if (top == 0) {
        pid_t tracee = getpid();
        pid_t tr = fork();
        if (tr == 0) {
            char msg[96]; int n, st = 0, r;
            close(pf[0]); close(rp[0]);
            if (ptrace(PTRACE_ATTACH, tracee, 0, 0)) { n = snprintf(msg, sizeof msg, "attach errno=%d", errno); write(rp[1], msg, n); _exit(0); }
            waitpid(tracee, &st, 0);
            ptrace(PTRACE_CONT, tracee, 0, 0);
            write(pf[1], "A", 1);
            long long t0 = b32_now_ms();
            for (;;) {
                r = wait(&st);
                if (r == tracee) { n = snprintf(msg, sizeof msg, "status=0x%x", st); break; }
                if (b32_now_ms() - t0 > 2000) { n = snprintf(msg, sizeof msg, "none in 2s (wait=%d errno=%d)", r, errno); break; }
                if (r > 0 && WIFSTOPPED(st)) ptrace(PTRACE_CONT, r, 0, 0);
            }
            write(rp[1], msg, n);
            _exit(0);
        }
        prctl(PR_SET_PTRACER, tr, 0, 0, 0);
        char c; close(pf[1]); read(pf[0], &c, 1);
        if (kill_it) kill(getpid(), SIGKILL);
        _exit(3);
    }
    close(pf[0]); close(pf[1]); close(rp[1]);
    int st = 0; waitpid(top, &st, 0);
    char buf[96] = { 0 };
    int n = read(rp[0], buf, sizeof buf - 1);
    close(rp[0]);
    snprintf(out, outn, "%s", n > 0 ? buf : "no answer");
    unsigned want = kill_it ? 0x9u : 0x300u;
    char exp[24]; snprintf(exp, sizeof exp, "status=0x%x", want);
    return n > 0 && strcmp(buf, exp) == 0;
}
static void case_ptrace_tracee_exit_reported(void) {
    char a[96], b[96], det[220];
    int ok_kill = b32_round(1, a, sizeof a);
    int ok_exit = b32_round(0, b, sizeof b);
    snprintf(det, sizeof(det), "SIGKILL: %s | exit(3): %s", a, b);
    report_case("ptrace_tracee_exit_reported", ok_kill && ok_exit, det);
}
/* Batch 33: closing the last listener fd answers a pending notification
 * ENOSYS (seccomp_bpf user_notification_closed_listener). */
static int b33_install_notif(void) {
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_getppid, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_USER_NOTIF),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog p = { 4, f };
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    return syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_NEW_LISTENER, &p);
}
static void case_seccomp_notif_closed_listener(void) {
    char det[200];
    int answered = 0, rounds = 3;
    long long worst = 0;
    for (int i = 0; i < rounds; i++) {
        int rp[2];
        if (pipe(rp)) break;
        pid_t w = fork();
        if (w == 0) {
            close(rp[0]);
            int l = b33_install_notif();
            pid_t c = fork();
            if (c == 0) {
                close(l);
                long r = syscall(__NR_getppid);  /* queued while the parent holds the listener */
                _exit(r == -1 && errno == ENOSYS ? 0 : 1);
            }
            usleep(100000);
            close(l);
            struct timespec t0, t1;
            clock_gettime(CLOCK_MONOTONIC, &t0);
            int st = 0; pid_t r = 0; long long ms = 0;
            for (;;) {
                r = waitpid(c, &st, WNOHANG);
                clock_gettime(CLOCK_MONOTONIC, &t1);
                ms = (t1.tv_sec - t0.tv_sec) * 1000LL + (t1.tv_nsec - t0.tv_nsec) / 1000000;
                if (r != 0 || ms > 2000) break;
                usleep(5000);
            }
            if (r == 0) { kill(c, SIGKILL); waitpid(c, &st, 0); ms = -1; }
            else if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) ms = -2;
            write(rp[1], &ms, sizeof ms);
            _exit(0);
        }
        close(rp[1]);
        long long ms = -3;
        if (read(rp[0], &ms, sizeof ms) != sizeof ms) ms = -3;
        close(rp[0]);
        waitpid(w, NULL, 0);
        if (ms >= 0) { answered++; if (ms > worst) worst = ms; }
        else if (worst >= 0) worst = ms;
    }
    snprintf(det, sizeof(det), "%d/%d pending getppid() answered ENOSYS after close; worst=%lldms (-1: still blocked after 2s)",
             answered, rounds, worst);
    report_case("seccomp_notif_closed_listener", answered == rounds, det);
}
/* Batch 34: NOTIF_RECV gives the task's pid as the receiver sees it: the
 * pid from the same namespace, 0 from a sibling namespace (seccomp_bpf
 * user_notification_sibling_pid_ns). */
static void case_seccomp_notif_recv_pid_ns(void) {
    char det[200];
    int l = b33_install_notif();
    if (l < 0) { report_case("seccomp_notif_recv_pid_ns", 0, "no listener"); return; }
    struct seccomp_notif req;
    struct seccomp_notif_resp resp;
    /* Same namespace: the receiver sees the task's pid. */
    pid_t t1 = fork();
    if (t1 == 0) _exit(syscall(__NR_getppid) == 42 ? 0 : 1);
    alarm(5);
    memset(&req, 0, sizeof req);
    int r1 = ioctl(l, SECCOMP_IOCTL_NOTIF_RECV, &req);
    pid_t seen1 = req.pid;
    memset(&resp, 0, sizeof resp);
    resp.id = req.id; resp.val = 42;
    ioctl(l, SECCOMP_IOCTL_NOTIF_SEND, &resp);
    int st1 = -1; waitpid(t1, &st1, 0);
    /* Sibling namespace: a receiver in a new pid namespace cannot see it. */
    pid_t t2 = fork();
    if (t2 == 0) _exit(syscall(__NR_getppid) == 42 ? 0 : 1);
    int rp[2]; pipe(rp);
    int u = unshare(CLONE_NEWPID);
    pid_t rcv = fork();
    if (rcv == 0) {
        struct seccomp_notif q; struct seccomp_notif_resp a;
        memset(&q, 0, sizeof q);
        int r = ioctl(l, SECCOMP_IOCTL_NOTIF_RECV, &q);
        long long out = r == 0 ? (long long)q.pid : -1000 - errno;
        memset(&a, 0, sizeof a);
        a.id = q.id; a.val = 42;
        ioctl(l, SECCOMP_IOCTL_NOTIF_SEND, &a);
        write(rp[1], &out, sizeof out);
        _exit(0);
    }
    long long seen2 = -2;
    if (read(rp[0], &seen2, sizeof seen2) != sizeof seen2) seen2 = -3;
    int st2 = -1; waitpid(t2, &st2, 0);
    waitpid(rcv, NULL, 0);
    alarm(0);
    snprintf(det, sizeof(det), "same ns: recv=%d pid=%d (task %d) exit=0x%x | sibling ns: unshare=%d pid=%lld exit=0x%x",
             r1, seen1, t1, st1, u, seen2, st2);
    report_case("seccomp_notif_recv_pid_ns", r1 == 0 && seen1 == t1 && st1 == 0 && u == 0 && seen2 == 0 && st2 == 0, det);
}
/* Batch 35: a supervisor that answers and then closes the listener at once
 * leaves its task the answer (tools/debug-smoke.sh's user_notif check). */
static void case_seccomp_notif_reply_then_close(void) {
    char det[160];
    int ok = 0, rounds = 5, last = -1;
    for (int i = 0; i < rounds; i++) {
        pid_t w = fork();
        if (w == 0) {
            int l = b33_install_notif();
            if (l < 0) _exit(10);
            pid_t c = fork();
            if (c == 0) {
                close(l);
                _exit(syscall(__NR_getppid) == 0x1337 ? 0 : 20);
            }
            struct seccomp_notif req;
            memset(&req, 0, sizeof req);
            alarm(5);
            if (ioctl(l, SECCOMP_IOCTL_NOTIF_RECV, &req) != 0) _exit(15);
            struct seccomp_notif_resp resp;
            memset(&resp, 0, sizeof resp);
            resp.id = req.id; resp.val = 0x1337;
            if (ioctl(l, SECCOMP_IOCTL_NOTIF_SEND, &resp) != 0) _exit(17);
            close(l);
            int st = 0;
            if (waitpid(c, &st, 0) != c || !WIFEXITED(st)) _exit(18);
            _exit(WEXITSTATUS(st));
        }
        int st = 0;
        waitpid(w, &st, 0);
        last = WIFEXITED(st) ? WEXITSTATUS(st) : -WTERMSIG(st);
        if (last == 0) ok++;
    }
    snprintf(det, sizeof(det), "%d/%d tasks got the answer sent just before the close (last exit %d; 20: ENOSYS)", ok, rounds, last);
    report_case("seccomp_notif_reply_then_close", ok == rounds, det);
}
/* Batch 36: a thread's exit follows do_exit()'s order: its PTRACE_EVENT_EXIT
 * stop, then its robust list, then clear_child_tid and the joiner's wakeup.
 * The dead thread holds many robust mutexes so that a joiner woken too early
 * finds them before the kernel has marked them. */
#define B36_NM 2000
static pthread_mutex_t *b36_mx;
static int b36_nlock;
static void b36_init(void) {
    b36_mx = calloc(B36_NM, sizeof *b36_mx);
    pthread_mutexattr_t a;
    pthread_mutexattr_init(&a);
    pthread_mutexattr_setrobust(&a, PTHREAD_MUTEX_ROBUST);
    for (int i = 0; i < B36_NM; i++) pthread_mutex_init(&b36_mx[i], &a);
}
static void *b36_locker(void *x) {
    (void)x;
    for (int i = 0; i < b36_nlock; i++) pthread_mutex_lock(&b36_mx[i]);
    return NULL;
}
static void case_exit_robust_owner_died_at_join(void) {
    char det[160];
    int rounds = 20, owner_died = 0, last = 0;
    b36_init();
    b36_nlock = B36_NM;
    for (int r = 0; r < rounds; r++) {
        pthread_t t;
        pthread_create(&t, NULL, b36_locker, NULL);
        pthread_join(t, NULL);
        /* The first mutex locked is the last on the robust list. */
        last = pthread_mutex_trylock(&b36_mx[0]);
        if (last == EOWNERDEAD) owner_died++;
        for (int i = 0; i < B36_NM; i++) {
            if (i > 0 || last == EBUSY) pthread_mutex_lock(&b36_mx[i]);
            pthread_mutex_consistent(&b36_mx[i]);
            pthread_mutex_unlock(&b36_mx[i]);
        }
    }
    snprintf(det, sizeof(det), "trylock after pthread_join gave EOWNERDEAD %d/%d (last %d; %d is EBUSY)", owner_died, rounds, last, EBUSY);
    report_case("exit_robust_owner_died_at_join", owner_died == rounds, det);
}
static struct sock_filter b36_allow_f[] = { BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW) };
static struct sock_fprog b36_allow = { 1, b36_allow_f };
/* The leader's clear_child_tid word: the sibling waits for the kernel to
 * clear it, not for glibc's pthread_join, which can return before that. */
static volatile int b36_leader_tid;
static void *b36_tsync_sibling(void *x) {
    (void)x;
    int v;
    while ((v = b36_leader_tid) != 0) syscall(SYS_futex, &b36_leader_tid, FUTEX_WAIT, v, NULL, NULL, 0);
    long r = syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_TSYNC, &b36_allow);
    _exit(r == 0 ? 0 : 3);
}
/* seccomp_bpf's tsync_vs_dead_thread_leader, with the leader holding many
 * robust mutexes. */
static void case_seccomp_tsync_after_leader_exit(void) {
    char det[160];
    int rounds = 20, ok = 0, last = 0;
    b36_init();
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    for (int r = 0; r < rounds; r++) {
        pid_t c = fork();
        if (c == 0) {
            b36_leader_tid = (int)syscall(SYS_gettid);
            syscall(SYS_set_tid_address, &b36_leader_tid);
            pthread_t t;
            pthread_create(&t, NULL, b36_tsync_sibling, NULL);
            syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &b36_allow);
            for (int i = 0; i < B36_NM; i++) pthread_mutex_lock(&b36_mx[i]);
            pthread_exit(NULL);
        }
        int st = 0;
        waitpid(c, &st, 0);
        last = WIFEXITED(st) ? WEXITSTATUS(st) : -WTERMSIG(st);
        if (last == 0) ok++;
    }
    snprintf(det, sizeof(det), "TSYNC once the kernel cleared the exited leader's tid succeeded %d/%d (last exit %d; 3: blocked)", ok, rounds, last);
    report_case("seccomp_tsync_after_leader_exit", ok == rounds, det);
}
static volatile int *b36_shm;
static void *b36_exiter(void *x) {
    (void)x;
    b36_shm[0] = syscall(SYS_gettid);
    while (!b36_shm[1]) usleep(1000);
    return NULL;
}
static void case_ptrace_event_exit_before_join(void) {
    char det[160];
    b36_shm = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    pid_t ch = fork();
    if (ch == 0) {
        pthread_t t;
        pthread_create(&t, NULL, b36_exiter, NULL);
        pthread_join(t, NULL);
        b36_shm[2] = 1;
        for (;;) pause();
    }
    while (!b36_shm[0]) usleep(1000);
    pid_t tid = b36_shm[0];
    if (ptrace(PTRACE_SEIZE, tid, 0, PTRACE_O_TRACEEXIT) != 0) {
        snprintf(det, sizeof(det), "PTRACE_SEIZE errno=%d", errno);
        kill(ch, SIGKILL); waitpid(ch, NULL, 0);
        report_case("ptrace_event_exit_before_join", 0, det);
        return;
    }
    b36_shm[1] = 1;
    int st = 0;
    pid_t w = waitpid(tid, &st, __WALL);
    int stopped = w == tid && WIFSTOPPED(st) && (st >> 8) == (SIGTRAP | (PTRACE_EVENT_EXIT << 8));
    usleep(300000);
    int during = b36_shm[2];
    ptrace(PTRACE_CONT, tid, 0, 0);
    waitpid(tid, &st, __WALL);
    for (int i = 0; i < 2000 && !b36_shm[2]; i++) usleep(1000);
    int after = b36_shm[2];
    kill(ch, SIGKILL); waitpid(ch, NULL, 0);
    snprintf(det, sizeof(det), "event-exit stop=%d, joiner returned during the stop=%d, after it=%d", stopped, during, after);
    report_case("ptrace_event_exit_before_join", stopped && !during && after, det);
}
/* Batch 37: NOTIF_RECV gives the id of the thread that made the call. */
static volatile int b37_tid;
static void *b37_caller(void *x) {
    (void)x;
    b37_tid = syscall(SYS_gettid);
    return (void *)syscall(__NR_getppid);
}
static void case_seccomp_notif_recv_thread_id(void) {
    char det[160];
    int l = b33_install_notif();
    if (l < 0) {
        snprintf(det, sizeof(det), "install errno=%d", errno);
        report_case("seccomp_notif_recv_thread_id", 0, det);
        return;
    }
    pthread_t t;
    pthread_create(&t, NULL, b37_caller, NULL);
    struct seccomp_notif req;
    memset(&req, 0, sizeof req);
    alarm(5);
    int rc = ioctl(l, SECCOMP_IOCTL_NOTIF_RECV, &req);
    struct seccomp_notif_resp resp;
    memset(&resp, 0, sizeof resp);
    resp.id = req.id; resp.val = 0x1337;
    ioctl(l, SECCOMP_IOCTL_NOTIF_SEND, &resp);
    void *rv;
    pthread_join(t, &rv);
    snprintf(det, sizeof(det), "recv=%d req.pid=%d caller tid=%d process pid=%d answer=0x%lx", rc, req.pid, b37_tid, getpid(), (long)rv);
    report_case("seccomp_notif_recv_thread_id", rc == 0 && req.pid == b37_tid && (long)rv == 0x1337, det);
}
/* Batch 38: a task moved to another CPU runs as soon as it would have there.
 * 7 busy loops on CPU0 and 5 on CPU1, so CPU1's vruntime clock runs ahead of
 * CPU0's. A thread made by a creator pinned to CPU1 starts on CPU1; glibc
 * then moves it to CPU0 (the affinity attribute) before it first runs. */
static volatile uint64_t b38_ran_ns;
static void *b38_thread(void *a) { b38_ran_ns = now_ns(CLOCK_MONOTONIC); return a; }
static void b38_pin(pid_t p, int cpu) { cpu_set_t s; CPU_ZERO(&s); CPU_SET(cpu, &s); sched_setaffinity(p, sizeof s, &s); }
static void case_sched_moved_task_runs(void) {
    char det[200];
    if (sysconf(_SC_NPROCESSORS_ONLN) < 2) { report_case("sched_moved_task_runs", 0, "fewer than 2 CPUs"); return; }
    volatile uint64_t *res = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (res == MAP_FAILED) { report_case("sched_moved_task_runs", 0, "mmap"); return; }
    res[0] = res[1] = res[2] = 0;
    pid_t kid = fork();
    if (kid == 0) {
        pid_t sp[12];
        for (int i = 0; i < 12; i++) { sp[i] = fork(); if (sp[i] == 0) { b38_pin(0, i < 7 ? 0 : 1); for (;;) ; } }
        sleep(3);
        uint64_t worst = 0, sum = 0; int rounds = 3;
        for (int r = 0; r < rounds; r++) {
            b38_pin(0, 1);
            pthread_attr_t at; pthread_attr_init(&at);
            cpu_set_t s; CPU_ZERO(&s); CPU_SET(0, &s);
            pthread_attr_setaffinity_np(&at, sizeof s, &s);
            b38_ran_ns = 0;
            uint64_t t0 = now_ns(CLOCK_MONOTONIC);
            pthread_t t; pthread_create(&t, &at, b38_thread, NULL); pthread_join(t, NULL);
            uint64_t d = b38_ran_ns > t0 ? b38_ran_ns - t0 : 0;
            sum += d; if (d > worst) worst = d;
            pthread_attr_destroy(&at);
        }
        for (int i = 0; i < 12; i++) { kill(sp[i], SIGKILL); waitpid(sp[i], NULL, 0); }
        res[0] = worst; res[1] = sum / rounds; res[2] = 1;
        _exit(0);
    }
    waitpid(kid, NULL, 0);
    snprintf(det, sizeof(det), "create to first run on the other CPU: worst %llu us, avg %llu us over 3 threads (limit 250000 us)",
             (unsigned long long)(res[0] / 1000), (unsigned long long)(res[1] / 1000));
    report_case("sched_moved_task_runs", res[2] == 1 && res[0] < 250000000ULL, det);
    munmap((void *)res, 4096);
}

/* Batch 39: poll() sees a 1-byte pipe write made while it subscribes. The
 * 1-byte write fast path checked for pollers before storing the byte and never
 * notified them, so a poller that subscribed in between slept to its timeout. */
static void case_pipe_poll_sees_1byte_write(void) {
    char det[200];
    if (sysconf(_SC_NPROCESSORS_ONLN) < 2) { report_case("pipe_poll_sees_1byte_write", 0, "fewer than 2 CPUs"); return; }
    volatile long *res = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (res == MAP_FAILED) { report_case("pipe_poll_sees_1byte_write", 0, "mmap"); return; }
    res[0] = res[1] = res[2] = 0;
    pid_t kid = fork();
    if (kid == 0) {
        pid_t sp[12];
        for (int i = 0; i < 12; i++) { sp[i] = fork(); if (sp[i] == 0) { int st; for (;;) wait(&st); } }
        int a[2], b[2];
        if (pipe(a) || pipe(b)) _exit(1);
        int rounds = 600;
        b38_pin(0, 1);
        pid_t c = fork();
        if (c == 0) {
            char ch = 'a';
            b38_pin(0, 0);
            for (int i = 0; i < rounds; i++) { if (write(a[1], &ch, 1) != 1 || read(b[0], &ch, 1) != 1) _exit(2); }
            _exit(0);
        }
        int late = 0; uint64_t worst = 0; char ch;
        for (int i = 0; i < rounds; i++) {
            uint64_t t0 = now_ns(CLOCK_MONOTONIC);
            struct pollfd pf = { a[0], POLLIN, 0 };
            poll(&pf, 1, 1000);
            uint64_t d = now_ns(CLOCK_MONOTONIC) - t0;
            if (d > worst) worst = d;
            if (d >= 900000000ULL) late++;
            if (read(a[0], &ch, 1) != 1 || write(b[1], &ch, 1) != 1) break;
        }
        waitpid(c, NULL, 0);
        for (int i = 0; i < 12; i++) { kill(sp[i], SIGKILL); waitpid(sp[i], NULL, 0); }
        res[0] = late; res[1] = (long)(worst / 1000); res[2] = 1;
        _exit(0);
    }
    waitpid(kid, NULL, 0);
    snprintf(det, sizeof(det), "polls that ran to their 1 s timeout although the byte was written: %ld of 600 (worst wait %ld us)", res[0], res[1]);
    report_case("pipe_poll_sees_1byte_write", res[2] == 1 && res[0] == 0, det);
    munmap((void *)res, 4096);
}

/* ---- Batch 40: the LTP syscalls gaps at b96 (stock 7.3 passes each). ---- */

#define B40_CHK(cond, ...) do { if (!(cond)) { ok = 0; dl += snprintf(det + dl, dl < (int)sizeof(det) ? sizeof(det) - dl : 0, __VA_ARGS__); } } while (0)

/* readlink03/readlinkat02: do_readlinkat() takes an int bufsiz and refuses
 * one <= 0 with EINVAL, before it looks at the name. */
static void case_readlink_bufsiz_einval(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    char buf[64];
    unlink("/tmp/rm_rl_link");
    B40_CHK(symlink("/tmp/rm_rl_target", "/tmp/rm_rl_link") == 0, "symlink errno=%d; ", errno);
    errno = 0;
    long r = syscall(SYS_readlinkat, AT_FDCWD, "/tmp/rm_rl_link", buf, 0);
    B40_CHK(r == -1 && errno == EINVAL, "bufsiz 0: r=%ld errno=%d; ", r, errno);
    errno = 0;
    r = syscall(SYS_readlinkat, AT_FDCWD, "/tmp/rm_rl_link", NULL, 0);
    B40_CHK(r == -1 && errno == EINVAL, "NULL,0: r=%ld errno=%d; ", r, errno);
    errno = 0;
    r = syscall(SYS_readlinkat, AT_FDCWD, "/tmp/rm_rl_link", buf, (size_t)-1);
    B40_CHK(r == -1 && errno == EINVAL, "bufsiz -1: r=%ld errno=%d; ", r, errno);
    r = syscall(SYS_readlinkat, AT_FDCWD, "/tmp/rm_rl_link", buf, sizeof(buf));
    B40_CHK(r == 17, "bufsiz 64: r=%ld errno=%d; ", r, errno);
    unlink("/tmp/rm_rl_link");
    report_case("readlink_bufsiz_einval", ok, det);
}

/* sigaltstack02: do_sigaltstack() refuses a mode other than 0, SS_ONSTACK or
 * SS_DISABLE (SS_AUTODISARM aside) with EINVAL, and on arm64 a stack under
 * MINSIGSTKSZ (5120) with ENOMEM. */
static void case_sigaltstack_mode_and_size(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    static char stk[65536];
    stack_t ss, old;
    memset(&ss, 0, sizeof(ss));
    ss.ss_sp = stk;
    ss.ss_size = 5119;
    ss.ss_flags = 0;
    errno = 0;
    int r = sigaltstack(&ss, NULL);
    B40_CHK(r == -1 && errno == ENOMEM, "size 5119: r=%d errno=%d; ", r, errno);
    ss.ss_size = 5120;
    r = sigaltstack(&ss, NULL);
    B40_CHK(r == 0, "size 5120: r=%d errno=%d; ", r, errno);
    ss.ss_size = sizeof(stk);
    ss.ss_flags = 4;
    errno = 0;
    r = sigaltstack(&ss, NULL);
    B40_CHK(r == -1 && errno == EINVAL, "flags 4: r=%d errno=%d; ", r, errno);
    ss.ss_flags = SS_ONSTACK | SS_DISABLE;
    errno = 0;
    r = sigaltstack(&ss, NULL);
    B40_CHK(r == -1 && errno == EINVAL, "flags 3: r=%d errno=%d; ", r, errno);
    ss.ss_flags = SS_ONSTACK;
    r = sigaltstack(&ss, NULL);
    B40_CHK(r == 0, "SS_ONSTACK: r=%d errno=%d; ", r, errno);
    memset(&old, 0, sizeof(old));
    r = sigaltstack(NULL, &old);
    B40_CHK(r == 0 && old.ss_sp == stk && old.ss_size == sizeof(stk) && old.ss_flags == 0,
            "readback: r=%d sp_ok=%d size=%zu flags=%d; ", r, old.ss_sp == stk, old.ss_size, old.ss_flags);
    ss.ss_flags = SS_DISABLE;
    r = sigaltstack(&ss, NULL);
    memset(&old, 0, sizeof(old));
    sigaltstack(NULL, &old);
    B40_CHK(r == 0 && old.ss_flags == SS_DISABLE, "disable: r=%d flags=%d; ", r, old.ss_flags);
    report_case("sigaltstack_mode_and_size", ok, det);
}

/* setgroups03/04: setgroups() checks permission (EPERM), then the count
 * against NGROUPS_MAX 65536 (EINVAL), then reads the list (EFAULT). */
static void case_setgroups_order(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    static gid_t g[4] = {0, 0, 0, 0};
    errno = 0;
    long r = syscall(SYS_setgroups, 65537, g);
    B40_CHK(r == -1 && errno == EINVAL, "65537: r=%ld errno=%d; ", r, errno);
    /* 65536 entries, of which only the first page is mapped */
    char *m = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m != MAP_FAILED) {
        memset(m, 0, 4096);
        mprotect(m + 4096, 4096, PROT_NONE);
        errno = 0;
        r = syscall(SYS_setgroups, 65536, m);
        B40_CHK(r == -1 && errno == EFAULT, "65536 short buffer: r=%ld errno=%d; ", r, errno);
        munmap(m, 8192);
    }
    errno = 0;
    r = syscall(SYS_setgroups, 2, (gid_t *)8);
    B40_CHK(r == -1 && errno == EFAULT, "bad pointer: r=%ld errno=%d; ", r, errno);
    pid_t c = fork();
    if (c == 0) {
        if (setresuid(65534, 65534, 65534) != 0) _exit(10);
        errno = 0;
        long rr = syscall(SYS_setgroups, 65537, NULL);
        _exit(rr == -1 && errno == EPERM ? 0 : 20 + (errno < 30 ? errno : 29));
    }
    int st = 0;
    waitpid(c, &st, 0);
    B40_CHK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "unprivileged 65537: child status=%d (want EPERM); ", WIFEXITED(st) ? WEXITSTATUS(st) : -1);
    report_case("setgroups_order", ok, det);
}

/* memfd_create01: O_TRUNC on a write-sealed memfd succeeds (only
 * F_SEAL_SHRINK stops a shrink, shmem_setattr()); F_SEAL_SHRINK refuses it. */
static void case_memfd_trunc_write_sealed(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    char path[64], buf[4096];
    memset(buf, 'x', sizeof(buf));
    int fd = (int)syscall(SYS_memfd_create, "rm_seal_w", 2 /* MFD_ALLOW_SEALING */);
    B40_CHK(fd >= 0, "memfd errno=%d; ", errno);
    if (fd >= 0) {
        B40_CHK(write(fd, buf, sizeof(buf)) == (ssize_t)sizeof(buf), "write errno=%d; ", errno);
        B40_CHK(fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE) == 0, "seal write errno=%d; ", errno);
        snprintf(path, sizeof(path), "/proc/self/fd/%d", fd);
        errno = 0;
        int f2 = open(path, O_RDWR | O_CREAT | O_TRUNC, 0600);
        struct stat sb;
        memset(&sb, 0, sizeof(sb));
        fstat(fd, &sb);
        B40_CHK(f2 >= 0 && sb.st_size == 0, "write-sealed O_TRUNC: fd=%d errno=%d size=%lld; ", f2, errno, (long long)sb.st_size);
        if (f2 >= 0) close(f2);
        close(fd);
    }
    fd = (int)syscall(SYS_memfd_create, "rm_seal_s", 2);
    if (fd >= 0) {
        B40_CHK(write(fd, buf, sizeof(buf)) == (ssize_t)sizeof(buf), "write2 errno=%d; ", errno);
        B40_CHK(fcntl(fd, F_ADD_SEALS, F_SEAL_SHRINK) == 0, "seal shrink errno=%d; ", errno);
        snprintf(path, sizeof(path), "/proc/self/fd/%d", fd);
        errno = 0;
        int f2 = open(path, O_RDWR | O_TRUNC);
        B40_CHK(f2 == -1 && errno == EPERM, "shrink-sealed O_TRUNC: fd=%d errno=%d; ", f2, errno);
        if (f2 >= 0) close(f2);
        close(fd);
    }
    report_case("memfd_trunc_write_sealed", ok, det);
}

/* personality02: poll_select_finish() leaves select()'s timeout alone under
 * STICKY_TIMEOUTS; without it the time left (here 0) is written back. */
static void case_select_sticky_timeouts(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    int p[2];
    if (pipe(p) != 0) { report_case("select_sticky_timeouts", 0, "pipe failed"); return; }
    int old = personality(0xffffffff);
    personality(0x0000 | 0x4000000 /* PER_LINUX | STICKY_TIMEOUTS */);
    fd_set rf;
    FD_ZERO(&rf);
    FD_SET(p[0], &rf);
    struct timeval tv = {0, 10000};
    int r = select(p[0] + 1, &rf, NULL, NULL, &tv);
    B40_CHK(r == 0 && tv.tv_sec == 0 && tv.tv_usec == 10000, "sticky: r=%d tv=%ld.%06ld; ", r, (long)tv.tv_sec, (long)tv.tv_usec);
    personality(0);
    FD_ZERO(&rf);
    FD_SET(p[0], &rf);
    tv.tv_sec = 0;
    tv.tv_usec = 10000;
    r = select(p[0] + 1, &rf, NULL, NULL, &tv);
    B40_CHK(r == 0 && tv.tv_sec == 0 && tv.tv_usec == 0, "not sticky: r=%d tv=%ld.%06ld; ", r, (long)tv.tv_sec, (long)tv.tv_usec);
    personality(old);
    close(p[0]);
    close(p[1]);
    report_case("select_sticky_timeouts", ok, det);
}

/* get_mempolicy01/mbind01: get_policy_nodemask() gives an empty mask for the
 * default policy and MPOL_LOCAL; with MPOL_F_ADDR a range mbind() never set
 * reports the default policy, not the task's. */
static void case_mempolicy_masks(void) {
    char det[320] = "";
    int dl = 0, ok = 1;
    unsigned long node0[16] = {1}, got[16];
    int mode = -1;
    long r = syscall(SYS_set_mempolicy, 1 /* MPOL_PREFERRED */, node0, 1025);
    B40_CHK(r == 0, "set PREFERRED{0}: errno=%d; ", errno);
    char *a = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    char *b = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    char *c = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    char *d = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    memset(got, 0xff, sizeof(got));
    r = syscall(SYS_get_mempolicy, &mode, got, 1024, 0, 0);
    B40_CHK(r == 0 && mode == 1 && got[0] == 1, "task: r=%ld mode=%d mask=%lx; ", r, mode, got[0]);
    memset(got, 0xff, sizeof(got));
    r = syscall(SYS_get_mempolicy, &mode, got, 1024, a, 2 /* MPOL_F_ADDR */);
    B40_CHK(r == 0 && mode == 0 && got[0] == 0, "unset range: r=%ld mode=%d mask=%lx; ", r, mode, got[0]);
    r = syscall(SYS_mbind, b, 4096, 0 /* MPOL_DEFAULT */, NULL, 0, 0);
    memset(got, 0xff, sizeof(got));
    long r2 = syscall(SYS_get_mempolicy, &mode, got, 1024, b, 2);
    B40_CHK(r == 0 && r2 == 0 && mode == 0 && got[0] == 0, "mbind DEFAULT: r=%ld/%ld mode=%d mask=%lx; ", r, r2, mode, got[0]);
    r = syscall(SYS_mbind, c, 4096, 4 /* MPOL_LOCAL */, NULL, 0, 0);
    memset(got, 0xff, sizeof(got));
    r2 = syscall(SYS_get_mempolicy, &mode, got, 1024, c, 2);
    B40_CHK(r == 0 && r2 == 0 && mode == 4 && got[0] == 0, "mbind LOCAL: r=%ld/%ld mode=%d mask=%lx; ", r, r2, mode, got[0]);
    r = syscall(SYS_mbind, d, 4096, 1 /* MPOL_PREFERRED */, NULL, 0, 0);
    memset(got, 0xff, sizeof(got));
    r2 = syscall(SYS_get_mempolicy, &mode, got, 1024, d, 2);
    B40_CHK(r == 0 && r2 == 0 && mode == 4 && got[0] == 0, "mbind PREFERRED{}: r=%ld/%ld mode=%d mask=%lx; ", r, r2, mode, got[0]);
    r = syscall(SYS_set_mempolicy, 1, NULL, 0);
    memset(got, 0xff, sizeof(got));
    r2 = syscall(SYS_get_mempolicy, &mode, got, 1024, 0, 0);
    B40_CHK(r == 0 && r2 == 0 && mode == 4 && got[0] == 0, "set PREFERRED{}: r=%ld/%ld mode=%d mask=%lx; ", r, r2, mode, got[0]);
    r = syscall(SYS_set_mempolicy, 0, NULL, 0);
    memset(got, 0xff, sizeof(got));
    r2 = syscall(SYS_get_mempolicy, &mode, got, 1024, 0, 0);
    B40_CHK(r == 0 && r2 == 0 && mode == 0 && got[0] == 0, "set DEFAULT: r=%ld/%ld mode=%d mask=%lx; ", r, r2, mode, got[0]);
    report_case("mempolicy_masks", ok, det);
}

/* landlock07: KEYCTL_SESSION_TO_PARENT gives the parent the caller's session
 * keyring (applied before the parent next runs in user space). */
static void case_keyctl_session_to_parent(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    long p0 = keyctl5(1 /* KEYCTL_JOIN_SESSION_KEYRING */, 0, 0, 0, 0);
    B40_CHK(p0 > 0, "parent join errno=%d; ", errno);
    int pf[2];
    if (pipe(pf) != 0) { report_case("keyctl_session_to_parent", 0, "pipe failed"); return; }
    pid_t c = fork();
    if (c == 0) {
        long cs = keyctl5(1, 0, 0, 0, 0);
        long r = keyctl5(18 /* KEYCTL_SESSION_TO_PARENT */, 0, 0, 0, 0);
        long out[2] = {cs, r == 0 ? 0 : -errno};
        if (write(pf[1], out, sizeof(out)) != (ssize_t)sizeof(out)) _exit(2);
        _exit(0);
    }
    long in[2] = {0, 0};
    ssize_t n = read(pf[0], in, sizeof(in));
    waitpid(c, NULL, 0);
    long now = keyctl5(0 /* KEYCTL_GET_KEYRING_ID */, (unsigned long)-3 /* session */, 0, 0, 0);
    B40_CHK(n == (ssize_t)sizeof(in) && in[1] == 0, "child: n=%zd session_to_parent=%ld; ", n, in[1]);
    B40_CHK(now == in[0] && now != p0, "parent session now=%ld child=%ld before=%ld; ", now, in[0], p0);
    report_case("keyctl_session_to_parent", ok, det);
}

/* msgstress01 (tst_get_free_pids()): /proc/sys/kernel/threads-max exists,
 * and writes outside [1, 0x3fffffff] are refused with EINVAL (sysctl_max_threads();
 * the boot default alone is clamped to at least MIN_THREADS, 20). */
static void case_threads_max_sysctl(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    char buf[32] = "";
    int fd = open("/proc/sys/kernel/threads-max", O_RDWR);
    B40_CHK(fd >= 0, "open errno=%d; ", errno);
    if (fd >= 0) {
        ssize_t n = read(fd, buf, sizeof(buf) - 1);
        long v = n > 0 ? strtol(buf, NULL, 10) : -1;
        B40_CHK(v >= 20 && v <= 0x3fffffff, "value=%ld; ", v);
        lseek(fd, 0, SEEK_SET);
        errno = 0;
        ssize_t w = write(fd, "0\n", 2);
        B40_CHK(w == -1 && errno == EINVAL, "write 0: w=%zd errno=%d; ", w, errno);
        lseek(fd, 0, SEEK_SET);
        errno = 0;
        w = write(fd, "1073741824\n", 11);
        B40_CHK(w == -1 && errno == EINVAL, "write 2^30: w=%zd errno=%d; ", w, errno);
        lseek(fd, 0, SEEK_SET);
        w = write(fd, buf, strlen(buf));
        B40_CHK(w == (ssize_t)strlen(buf), "write back: w=%zd errno=%d; ", w, errno);
        close(fd);
    }
    report_case("threads_max_sysctl", ok, det);
}

/* sendmsg02: a sender blocked on a full AF_UNIX datagram queue wakes when the
 * receiver closes and is refused (unix_dgram_sendmsg() sees SOCK_DEAD, looks
 * the name up again, and finds no socket). The wait only looked for room. */
static void case_unix_dgram_sender_wakes_on_close(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    struct sockaddr_un a;
    memset(&a, 0, sizeof(a));
    a.sun_family = AF_UNIX;
    strcpy(a.sun_path, "/tmp/rm_dgram_close");
    unlink(a.sun_path);
    int go[2], res[2];
    if (pipe(go) != 0 || pipe(res) != 0) { report_case("unix_dgram_sender_wakes_on_close", 0, "pipe failed"); return; }
    pid_t c = fork();
    if (c == 0) {
        close(go[1]);
        char b;
        if (read(go[0], &b, 1) != 1) _exit(2);
        alarm(10);
        int fd = socket(AF_UNIX, SOCK_DGRAM, 0);
        long out[3] = {0, 0, 0};
        for (int i = 0; i < 100000; i++) {
            uint64_t t0 = now_ns(CLOCK_MONOTONIC);
            if (sendto(fd, "x", 1, MSG_NOSIGNAL, (struct sockaddr *)&a, sizeof(a)) < 0) {
                out[1] = errno;
                out[2] = (long)((now_ns(CLOCK_MONOTONIC) - t0) / 1000000);
                break;
            }
            out[0]++;
        }
        if (write(res[1], out, sizeof(out)) != (ssize_t)sizeof(out)) _exit(3);
        _exit(0);
    }
    close(go[0]);
    int s = socket(AF_UNIX, SOCK_DGRAM, 0);
    B40_CHK(bind(s, (struct sockaddr *)&a, sizeof(a)) == 0, "bind errno=%d; ", errno);
    if (write(go[1], "g", 1) != 1) ok = 0;
    usleep(500000);
    close(s);
    long in[3] = {-1, -1, -1};
    ssize_t n = read(res[0], in, sizeof(in));
    int st = 0;
    waitpid(c, &st, 0);
    B40_CHK(n == (ssize_t)sizeof(in) && WIFEXITED(st), "child status=0x%x (killed by alarm: blocked past close); ", st);
    B40_CHK(in[1] == ECONNREFUSED && in[0] >= 10 && in[2] >= 100, "sent=%ld stop_errno=%ld blocked_ms=%ld; ", in[0], in[1], in[2]);
    unlink(a.sun_path);
    report_case("unix_dgram_sender_wakes_on_close", ok, det);
}

/* poll_select_finish(): ppoll() writes the time left back to its timeout
 * (Levia never did), and pselect6()/ppoll() leave it alone under
 * STICKY_TIMEOUTS. Raw syscalls: glibc's ppoll() hands the kernel a copy. */
static void case_ppoll_writes_back_time_left(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    int p[2];
    if (pipe(p) != 0) { report_case("ppoll_writes_back_time_left", 0, "pipe failed"); return; }
    struct pollfd pf = { .fd = p[0], .events = POLLIN };
    struct timespec ts = {0, 20000000};
    int r = (int)syscall(SYS_ppoll, &pf, 1, &ts, NULL, 8);
    B40_CHK(r == 0 && ts.tv_sec == 0 && ts.tv_nsec == 0, "ppoll 20ms: r=%d left=%ld.%09ld; ", r, (long)ts.tv_sec, ts.tv_nsec);
    ts.tv_sec = 5;
    ts.tv_nsec = 0;
    if (write(p[1], "x", 1) != 1) ok = 0;
    r = (int)syscall(SYS_ppoll, &pf, 1, &ts, NULL, 8);
    B40_CHK(r == 1 && ts.tv_sec == 4 && ts.tv_nsec > 900000000, "ppoll ready: r=%d left=%ld.%09ld; ", r, (long)ts.tv_sec, ts.tv_nsec);
    char c;
    if (read(p[0], &c, 1) != 1) ok = 0;
    int old = personality(0xffffffff);
    personality(0x4000000);
    ts.tv_sec = 0;
    ts.tv_nsec = 20000000;
    r = (int)syscall(SYS_ppoll, &pf, 1, &ts, NULL, 8);
    personality(old);
    B40_CHK(r == 0 && ts.tv_sec == 0 && ts.tv_nsec == 20000000, "ppoll sticky: r=%d left=%ld.%09ld; ", r, (long)ts.tv_sec, ts.tv_nsec);
    close(p[0]);
    close(p[1]);
    report_case("ppoll_writes_back_time_left", ok, det);
}

static void run_case(const char *name, void (*fn)(void)) {
    pid_t p = fork();
    if (p == 0) {
        alarm(60);
        fn();
        _exit(g_fail ? 1 : 0);
    }
    int st = 0;
    waitpid(p, &st, 0);
    if (WIFSIGNALED(st)) {
        char det[64];
        snprintf(det, sizeof(det), "case process killed by signal %d (timeout?)", WTERMSIG(st));
        report_case(name, 0, det);
    } else if (WEXITSTATUS(st) != 0) {
        g_fail = 1;
    }
}

static void loopback_up(void) {
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    struct ifreq ifr;
    memset(&ifr, 0, sizeof(ifr));
    strcpy(ifr.ifr_name, "lo");
    if (fd >= 0 && ioctl(fd, SIOCGIFFLAGS, &ifr) == 0 && !(ifr.ifr_flags & IFF_UP)) {
        ifr.ifr_flags |= IFF_UP;
        ioctl(fd, SIOCSIFFLAGS, &ifr);
    }
    if (fd >= 0) close(fd);
}

/* net.unix.max_dgram_qlen (10): a sender that is not the receiver's peer may
 * queue one more than that (unix_recvq_full()), a socketpair only up to its
 * buffer; the sysctl takes effect for sockets made after it is written. */
static int dq_count_sz(int c, const struct sockaddr_un *a, size_t sz) {
    static char b[1024];
    int n = 0;
    while (n < 100000) {
        ssize_t r = a ? sendto(c, b, sz, MSG_DONTWAIT, (const struct sockaddr *)a, sizeof *a)
                      : send(c, b, sz, MSG_DONTWAIT);
        if (r < 0) break;
        n++;
    }
    return n;
}

static int dq_count(int c, const struct sockaddr_un *a) { return dq_count_sz(c, a, 1); }

static int dq_server(const struct sockaddr_un *a) {
    int s = socket(AF_UNIX, SOCK_DGRAM, 0);
    unlink(a->sun_path);
    bind(s, (const struct sockaddr *)a, sizeof *a);
    return s;
}

static void case_unix_dgram_qlen(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    char q[32] = "";
    int fd = open("/proc/sys/net/unix/max_dgram_qlen", O_RDONLY);
    if (fd >= 0) { ssize_t n = read(fd, q, sizeof q - 1); if (n > 0) q[n] = 0; close(fd); }
    B40_CHK(fd >= 0 && strcmp(q, "10\n") == 0, "sysctl fd=%d q=%s; ", fd, q);
    struct sockaddr_un a = {.sun_family = AF_UNIX};
    strcpy(a.sun_path, "/tmp/rm_dq_srv");
    int s = dq_server(&a), c = socket(AF_UNIX, SOCK_DGRAM, 0);
    int n = dq_count(c, &a);
    B40_CHK(n == 11, "sendto queued=%d; ", n);
    close(c); close(s);
    s = dq_server(&a); c = socket(AF_UNIX, SOCK_DGRAM, 0);
    connect(c, (struct sockaddr *)&a, sizeof a);
    n = dq_count(c, NULL);
    struct pollfd pf = {.fd = c, .events = POLLOUT};
    poll(&pf, 1, 0);
    B40_CHK(n == 11 && !(pf.revents & POLLOUT), "connected queued=%d pollout=%d; ", n, !!(pf.revents & POLLOUT));
    close(c); close(s);
    s = dq_server(&a); c = socket(AF_UNIX, SOCK_DGRAM, 0);
    connect(c, (struct sockaddr *)&a, sizeof a);
    n = dq_count_sz(c, NULL, 1024);
    pf.revents = 0;
    poll(&pf, 1, 0);
    B40_CHK(n == 11 && !(pf.revents & POLLOUT), "connected 1k queued=%d pollout=%d; ", n, !!(pf.revents & POLLOUT));
    close(c); close(s);
    int sv[2];
    socketpair(AF_UNIX, SOCK_DGRAM, 0, sv);
    n = dq_count(sv[0], NULL);
    B40_CHK(n > 11, "socketpair queued=%d; ", n);
    close(sv[0]); close(sv[1]);
    fd = open("/proc/sys/net/unix/max_dgram_qlen", O_WRONLY);
    if (fd >= 0) {
        ssize_t w = write(fd, "50\n", 3);
        close(fd);
        s = dq_server(&a); c = socket(AF_UNIX, SOCK_DGRAM, 0);
        n = dq_count(c, &a);
        B40_CHK(w == 3 && n == 51, "after 50: w=%zd queued=%d; ", w, n);
        close(c); close(s);
        fd = open("/proc/sys/net/unix/max_dgram_qlen", O_WRONLY);
        errno = 0;
        w = write(fd, "-1\n", 3);
        B40_CHK(w == -1 && errno == EINVAL, "write -1: w=%zd errno=%d; ", w, errno);
        close(fd);
        fd = open("/proc/sys/net/unix/max_dgram_qlen", O_WRONLY);
        if (fd >= 0) { if (write(fd, "10\n", 3) != 3) ok = 0; close(fd); }
    } else { ok = 0; dl += snprintf(det + dl, sizeof det - dl > 0 ? sizeof det - dl : 0, "open wr errno=%d; ", errno); }
    unlink(a.sun_path);
    report_case("unix_dgram_qlen", ok, det);
}

/* A sender blocked on a datagram receiver whose queue has no room for its
 * whole message is woken as the receiver drains it, as unix_dgram_recvmsg()
 * wakes peer_wait on every dequeue. */
static void case_unix_dgram_sender_wakes_on_drain(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    for (int mode = 0; mode < 2; mode++) {
        int s, c;
        struct sockaddr_un a = {.sun_family = AF_UNIX};
        strcpy(a.sun_path, "/tmp/rm_dd_srv");
        if (mode == 0) {
            s = dq_server(&a);
            c = socket(AF_UNIX, SOCK_DGRAM, 0);
        } else {
            int sv[2];
            socketpair(AF_UNIX, SOCK_DGRAM, 0, sv);
            s = sv[0]; c = sv[1];
        }
        const int N = 8, SZ = 100000;
        pid_t pid = fork();
        if (pid == 0) {
            static char buf[100000];
            for (int i = 0; i < N; i++) {
                ssize_t r = mode == 0 ? sendto(c, buf, SZ, 0, (struct sockaddr *)&a, sizeof a) : send(c, buf, SZ, 0);
                if (r != SZ) _exit(10 + i);
            }
            _exit(0);
        }
        usleep(200000);
        static char rb[100000];
        int got = 0;
        while (got < N) {
            struct pollfd pf = {.fd = s, .events = POLLIN};
            if (poll(&pf, 1, 3000) <= 0) break;
            if (recv(s, rb, sizeof rb, 0) == SZ) got++;
        }
        kill(pid, SIGKILL);
        int st = 0;
        waitpid(pid, &st, 0);
        B40_CHK(got == N, "%s: received %d of %d; ", mode == 0 ? "sendto" : "socketpair", got, N);
        close(s); close(c);
        unlink(a.sun_path);
    }
    report_case("unix_dgram_sender_wakes_on_drain", ok, det);
}

/* unix_dgram_poll(): a full datagram or seqpacket queue is not writable, and
 * stays so after one message is taken (unix_writable(): at most a quarter of
 * the room in use). A sender polling a receiver that is not connected back to
 * it is woken when the receiver takes a message (unix_dgram_peer_wake_me()),
 * or closes (unix_release_sock() wakes peer_wait). */
static void case_unix_dgram_pollout(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    int types[2] = {SOCK_DGRAM, SOCK_SEQPACKET};
    for (int t = 0; t < 2; t++) {
        int sv[2];
        socketpair(AF_UNIX, types[t], 0, sv);
        int n = dq_count(sv[0], NULL);
        struct pollfd pf = {.fd = sv[0], .events = POLLOUT};
        poll(&pf, 1, 0);
        int full_out = !!(pf.revents & POLLOUT);
        char rb[16];
        recv(sv[1], rb, sizeof rb, 0);
        pf.revents = 0;
        poll(&pf, 1, 0);
        B40_CHK(n > 11 && !full_out && !(pf.revents & POLLOUT), "%s pair queued=%d pollout full=%d after_one=%d; ",
                t ? "seqpacket" : "dgram", n, full_out, !!(pf.revents & POLLOUT));
        close(sv[0]); close(sv[1]);
    }
    struct sockaddr_un a = {.sun_family = AF_UNIX};
    strcpy(a.sun_path, "/tmp/rm_dp_srv");
    for (int sub = 0; sub < 3; sub++) {
        /* 0: poll, 1: epoll, 2: epoll and the receiver closes instead of reading */
        int use_epoll = sub >= 1;
        int s = dq_server(&a), c = socket(AF_UNIX, SOCK_DGRAM, 0);
        connect(c, (struct sockaddr *)&a, sizeof a);
        int n = dq_count(c, NULL);
        int pfd[2];
        if (pipe(pfd)) { ok = 0; break; }
        pid_t pid = fork();
        if (pid == 0) {
            /* the receiver is the parent's alone, so its close releases it */
            close(s);
            struct timespec t0, t1;
            clock_gettime(CLOCK_MONOTONIC, &t0);
            int rv, rev = 0;
            if (use_epoll) {
                int ep = epoll_create1(0);
                struct epoll_event ev = {.events = EPOLLOUT, .data.fd = c}, out;
                epoll_ctl(ep, EPOLL_CTL_ADD, c, &ev);
                rv = epoll_wait(ep, &out, 1, 3000);
                if (rv > 0) rev = (int)out.events;
            } else {
                struct pollfd p = {.fd = c, .events = POLLOUT};
                rv = poll(&p, 1, 3000);
                rev = p.revents;
            }
            clock_gettime(CLOCK_MONOTONIC, &t1);
            int msg[3] = {rv, rev, (int)((t1.tv_sec - t0.tv_sec) * 1000 + (t1.tv_nsec - t0.tv_nsec) / 1000000)};
            if (write(pfd[1], msg, sizeof msg) != sizeof msg) _exit(1);
            _exit(0);
        }
        usleep(300000);
        char rb[16];
        if (sub == 2) {
            close(s);
            s = -1;
        } else {
            recv(s, rb, sizeof rb, 0);
        }
        int msg[3] = {0, 0, 0};
        if (read(pfd[0], msg, sizeof msg) != sizeof msg) msg[0] = -9;
        waitpid(pid, NULL, 0);
        B40_CHK(n == 11 && msg[0] == 1 && (msg[1] & POLLOUT) && msg[2] < 2000, "%s queued=%d rv=%d rev=0x%x ms=%d; ",
                sub == 2 ? "epoll_close" : use_epoll ? "epoll" : "poll", n, msg[0], msg[1], msg[2]);
        if (s >= 0) close(s);
        close(c); close(pfd[0]); close(pfd[1]);
        unlink(a.sun_path);
    }
    report_case("unix_dgram_pollout", ok, det);
}

static void fdl_get(int fd, char *out, size_t n) {
    char p[64];
    snprintf(p, sizeof p, "/proc/self/fd/%d", fd);
    ssize_t r = readlink(p, out, n - 1);
    if (r < 0) snprintf(out, n, "ERR%d", errno); else out[r] = 0;
}

/* /proc/<pid>/fd/N follows a file through rename(), as d_path follows the
 * dentry: the new name, across directories, and both sides of
 * RENAME_EXCHANGE. A file opened after the rename keeps its name, and a file
 * in a renamed directory is not " (deleted)". */
static void case_fd_link_follows_rename(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    char l[256];
    mkdir("/tmp/rm_rn", 0755);
    mkdir("/tmp/rm_rn/sub", 0755);
    int a = open("/tmp/rm_rn/a", O_CREAT | O_RDWR, 0644);
    rename("/tmp/rm_rn/a", "/tmp/rm_rn/b");
    fdl_get(a, l, sizeof l);
    B40_CHK(strcmp(l, "/tmp/rm_rn/b") == 0, "renamed=%s; ", l);
    rename("/tmp/rm_rn/b", "/tmp/rm_rn/sub/c");
    fdl_get(a, l, sizeof l);
    B40_CHK(strcmp(l, "/tmp/rm_rn/sub/c") == 0, "cross_dir=%s; ", l);
    int x = open("/tmp/rm_rn/x", O_CREAT | O_RDWR, 0644);
    rename("/tmp/rm_rn/x", "/tmp/rm_rn/y");
    int x2 = open("/tmp/rm_rn/x", O_CREAT | O_RDWR, 0644);
    fdl_get(x, l, sizeof l);
    B40_CHK(strcmp(l, "/tmp/rm_rn/y") == 0, "name_reused=%s; ", l);
    int e1 = open("/tmp/rm_rn/e1", O_CREAT | O_RDWR, 0644);
    int e2 = open("/tmp/rm_rn/e2", O_CREAT | O_RDWR, 0644);
    int rx = (int)syscall(SYS_renameat2, AT_FDCWD, "/tmp/rm_rn/e1", AT_FDCWD, "/tmp/rm_rn/e2", 2 /* RENAME_EXCHANGE */);
    char l2[256];
    fdl_get(e1, l, sizeof l);
    fdl_get(e2, l2, sizeof l2);
    B40_CHK(rx == 0 && strcmp(l, "/tmp/rm_rn/e2") == 0 && strcmp(l2, "/tmp/rm_rn/e1") == 0, "exchange rc=%d %s %s; ", rx, l, l2);
    /* a rename moves one link: a file opened by another link keeps that name */
    int h = open("/tmp/rm_rn/h", O_CREAT | O_RDWR, 0644);
    link("/tmp/rm_rn/h", "/tmp/rm_rn/h2");
    int h2 = open("/tmp/rm_rn/h2", O_RDWR);
    rename("/tmp/rm_rn/h", "/tmp/rm_rn/hz");
    char l3[256];
    fdl_get(h, l, sizeof l);
    fdl_get(h2, l3, sizeof l3);
    B40_CHK(strcmp(l, "/tmp/rm_rn/hz") == 0 && strcmp(l3, "/tmp/rm_rn/h2") == 0, "hard_link %s %s; ", l, l3);
    /* a file opened after the rename, by its new name, keeps it */
    int a2 = open("/tmp/rm_rn/sub/c", O_RDWR);
    fdl_get(a2, l, sizeof l);
    B40_CHK(strcmp(l, "/tmp/rm_rn/sub/c") == 0, "opened_after=%s; ", l);
    /* a file in a renamed directory still has a link: no " (deleted)" */
    mkdir("/tmp/rm_rn/d1", 0755);
    int dd = open("/tmp/rm_rn/d1/f", O_CREAT | O_RDWR, 0644);
    rename("/tmp/rm_rn/d1", "/tmp/rm_rn/d2");
    fdl_get(dd, l, sizeof l);
    B40_CHK(strstr(l, "(deleted)") == NULL, "dir_renamed=%s; ", l);
    close(a); close(a2); close(x); close(x2); close(e1); close(e2); close(dd); close(h); close(h2);
    unlink("/tmp/rm_rn/hz"); unlink("/tmp/rm_rn/h2");
    unlink("/tmp/rm_rn/sub/c"); unlink("/tmp/rm_rn/y"); unlink("/tmp/rm_rn/x");
    unlink("/tmp/rm_rn/e1"); unlink("/tmp/rm_rn/e2"); unlink("/tmp/rm_rn/d2/f");
    rmdir("/tmp/rm_rn/d2"); rmdir("/tmp/rm_rn/sub"); rmdir("/tmp/rm_rn");
    report_case("fd_link_follows_rename", ok, det);
}

/* /proc/<pid>/map_files: one link per mapping with a file, named
 * "<start>-<end>" in hex. stat() follows it to the mapped file (CRIU's
 * kerndat stats one for shared anonymous memory), readlink() gives the
 * file's path, and a private anonymous mapping has none. */
static void case_proc_map_files(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    long pg = sysconf(_SC_PAGESIZE);
    char *sh = mmap(NULL, pg, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    char *an = mmap(NULL, pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int fd = open("/tmp/rm_mf", O_CREAT | O_RDWR | O_TRUNC, 0644);
    char z[4096] = {0};
    if (fd < 0 || write(fd, z, sizeof z) != (ssize_t)sizeof z) ok = 0;
    char *fm = mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, fd, 0);
    struct stat fst;
    fstat(fd, &fst);
    char n_sh[64], n_an[64], n_fm[64], p[160], l[256];
    snprintf(n_sh, sizeof n_sh, "%lx-%lx", (unsigned long)sh, (unsigned long)sh + pg);
    snprintf(n_an, sizeof n_an, "%lx-%lx", (unsigned long)an, (unsigned long)an + pg);
    snprintf(n_fm, sizeof n_fm, "%lx-%lx", (unsigned long)fm, (unsigned long)fm + 4096);
    struct stat st;
    snprintf(p, sizeof p, "/proc/self/map_files/%s", n_sh);
    int r = stat(p, &st);
    B40_CHK(r == 0, "stat shared errno=%d; ", r ? errno : 0);
    r = lstat(p, &st);
    B40_CHK(r == 0 && S_ISLNK(st.st_mode), "lstat shared r=%d mode=%o; ", r, (unsigned)st.st_mode);
    ssize_t n = readlink(p, l, sizeof l - 1);
    if (n >= 0) l[n] = 0; else snprintf(l, sizeof l, "ERR%d", errno);
    B40_CHK(strcmp(l, "/dev/zero (deleted)") == 0, "shared link=%s; ", l);
    snprintf(p, sizeof p, "/proc/self/map_files/%s", n_fm);
    r = stat(p, &st);
    B40_CHK(r == 0 && st.st_ino == fst.st_ino && st.st_dev == fst.st_dev, "stat file r=%d ino=%lu/%lu; ", r,
            (unsigned long)st.st_ino, (unsigned long)fst.st_ino);
    n = readlink(p, l, sizeof l - 1);
    if (n >= 0) l[n] = 0; else snprintf(l, sizeof l, "ERR%d", errno);
    B40_CHK(strcmp(l, "/tmp/rm_mf") == 0, "file link=%s; ", l);
    int of = open(p, O_RDONLY);
    struct stat ost;
    B40_CHK(of >= 0 && fstat(of, &ost) == 0 && ost.st_ino == fst.st_ino, "open file fd=%d errno=%d; ", of, of < 0 ? errno : 0);
    if (of >= 0) close(of);
    /* the link's mode is the mapped file's f_mode (open O_RDWR here) */
    r = lstat(p, &st);
    B40_CHK(r == 0 && (st.st_mode & 07777) == 0600, "lstat file mode=%o; ", r == 0 ? (unsigned)st.st_mode : 0u);
    /* without capabilities: readlink and lstat work; following the link
     * (stat, open) is EPERM, as proc_map_files_get_link() */
    pid_t cp = fork();
    if (cp == 0) {
        int bad = 0;
        if (setresgid(65534, 65534, 65534) || setresuid(65534, 65534, 65534)) _exit(64);
        prctl(PR_SET_DUMPABLE, 1);
        char cl[256];
        ssize_t cn = readlink(p, cl, sizeof cl - 1);
        if (cn < 0) bad |= 1; else { cl[cn] = 0; if (strcmp(cl, "/tmp/rm_mf")) bad |= 1; }
        struct stat cst;
        if (lstat(p, &cst)) bad |= 2;
        errno = 0;
        if (stat(p, &cst) == 0 || errno != EPERM) bad |= 4;
        errno = 0;
        int cf = open(p, O_RDONLY);
        if (cf >= 0 || errno != EPERM) bad |= 8;
        _exit(bad);
    }
    int cst2 = 0;
    waitpid(cp, &cst2, 0);
    B40_CHK(WIFEXITED(cst2) && WEXITSTATUS(cst2) == 0, "unprivileged bits=%d (1 readlink, 2 lstat, 4 stat, 8 open); ",
            WIFEXITED(cst2) ? WEXITSTATUS(cst2) : -1);
    snprintf(p, sizeof p, "/proc/self/map_files/%s", n_an);
    errno = 0;
    r = lstat(p, &st);
    B40_CHK(r < 0 && errno == ENOENT, "private anon r=%d errno=%d; ", r, errno);
    int seen_sh = 0, seen_fm = 0, seen_an = 0;
    DIR *d = opendir("/proc/self/map_files");
    if (d) {
        struct dirent *e;
        while ((e = readdir(d))) {
            if (!strcmp(e->d_name, n_sh)) seen_sh = e->d_type == DT_LNK;
            if (!strcmp(e->d_name, n_fm)) seen_fm = e->d_type == DT_LNK;
            if (!strcmp(e->d_name, n_an)) seen_an = 1;
        }
        closedir(d);
    }
    B40_CHK(d && seen_sh && seen_fm && !seen_an, "readdir shared=%d file=%d anon=%d; ", seen_sh, seen_fm, seen_an);
    munmap(sh, pg); munmap(an, pg); munmap(fm, 4096);
    if (fd >= 0) close(fd);
    unlink("/tmp/rm_mf");
    report_case("proc_map_files", ok, det);
}

/* /proc/<pid>/auxv, personality and environ, their modes and the
 * task-directory listing, as fs/proc/base.c; PR_SET_MM_AUXV and PR_SET_MM_MAP
 * replace the whole saved vector (stock 7.3, probes p74 to p76). */
static long pe_read(const char *path, unsigned char *buf, long max) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -errno;
    long n = read(fd, buf, max);
    long e = n < 0 ? -errno : n;
    close(fd);
    return e;
}
static int pe_mode(const char *path) {
    struct stat st;
    return stat(path, &st) ? -errno : (int)(st.st_mode & 0177777);
}
static void case_proc_pid_entries(void) {
    char det[512] = "";
    int dl = 0, ok = 1;
    extern char **environ;
    static const struct { const char *n; int m; } modes[] = {
        {"auxv", 0100400}, {"personality", 0100400}, {"clear_refs", 0100200}, {"environ", 0100400},
        {"io", 0100400}, {"pagemap", 0100400}, {"syscall", 0100400}, {"mem", 0100600},
    };
    char p[160];
    for (unsigned i = 0; i < sizeof modes / sizeof modes[0]; i++) {
        snprintf(p, sizeof p, "/proc/self/%s", modes[i].n);
        int m = pe_mode(p);
        B40_CHK(m == modes[i].m, "mode %s=%o; ", modes[i].n, m);
    }
    /* auxv */
    unsigned long w[128];
    long n = pe_read("/proc/self/auxv", (unsigned char *)w, sizeof w);
    int pagesz = 0, hwcap = 0;
    for (long i = 0; i + 1 < n / 8; i += 2) {
        if (w[i] == AT_PAGESZ) pagesz = w[i + 1] == (unsigned long)getpagesize();
        if (w[i] == AT_HWCAP) hwcap = w[i + 1] == getauxval(AT_HWCAP);
    }
    B40_CHK(n >= 32 && n % 16 == 0 && w[n / 8 - 2] == 0 && pagesz && hwcap, "auxv n=%ld pagesz=%d hwcap=%d; ", n, pagesz, hwcap);
    unsigned long v[6] = {AT_PAGESZ, 4096, AT_UID, 7, 0, 0};
    int r = prctl(PR_SET_MM, PR_SET_MM_AUXV, (unsigned long)v, sizeof v, 0);
    unsigned long w2[128];
    long n2 = pe_read("/proc/self/auxv", (unsigned char *)w2, sizeof w2);
    B40_CHK(r == 0 && n2 == 48 && !memcmp(w2, v, 48), "set_mm_auxv r=%d n=%ld; ", r, n2);
    unsigned long one[2] = {AT_EUID, 9};
    r = prctl(PR_SET_MM, PR_SET_MM_AUXV, (unsigned long)one, sizeof one, 0);
    n2 = pe_read("/proc/self/auxv", (unsigned char *)w2, sizeof w2);
    B40_CHK(r == 0 && n2 == 32 && w2[0] == AT_EUID && w2[1] == 9 && w2[2] == 0, "set_mm_auxv one pair r=%d n=%ld; ", r, n2);
    static unsigned long big[64];
    r = prctl(PR_SET_MM, PR_SET_MM_AUXV, (unsigned long)big, 432, 0);
    errno = 0;
    int r2 = prctl(PR_SET_MM, PR_SET_MM_AUXV, (unsigned long)big, 440, 0);
    B40_CHK(r == 0 && r2 == -1 && errno == EINVAL, "auxv 432 r=%d, 440 r=%d errno=%d; ", r, r2, errno);
    r = prctl(PR_SET_MM, PR_SET_MM_AUXV, (unsigned long)w, n, 0);
    n2 = pe_read("/proc/self/auxv", (unsigned char *)w2, sizeof w2);
    B40_CHK(r == 0 && n2 == n && !memcmp(w, w2, n), "auxv restore r=%d n=%ld; ", r, n2);
    /* personality */
    char pb[32] = "";
    n = pe_read("/proc/self/personality", (unsigned char *)pb, sizeof pb - 1);
    pb[n > 0 ? n : 0] = 0;
    char want[32];
    snprintf(want, sizeof want, "%08x\n", (unsigned)personality(0xffffffff));
    B40_CHK(!strcmp(pb, want), "personality=%s; ", pb);
    int oldp = personality(0xffffffff);
    personality(ADDR_NO_RANDOMIZE);
    n = pe_read("/proc/self/personality", (unsigned char *)pb, sizeof pb - 1);
    pb[n > 0 ? n : 0] = 0;
    personality(oldp);
    B40_CHK(!strcmp(pb, "00040000\n"), "personality after set=%s; ", pb);
    /* environ: the exec-time strings */
    static char eb[65536];
    n = pe_read("/proc/self/environ", (unsigned char *)eb, sizeof eb);
    long wantn = 0;
    int same = 1;
    for (char **e = environ; *e; e++) {
        if (n >= wantn + (long)strlen(*e) + 1 && strcmp(eb + wantn, *e)) same = 0;
        wantn += strlen(*e) + 1;
    }
    B40_CHK(n == wantn && same, "environ n=%ld want=%ld same=%d; ", n, wantn, same);
    /* the task directory: clear_refs and auxv, none of the tgid-only entries */
    char t[96];
    snprintf(t, sizeof t, "/proc/self/task/%d", getpid());
    int seen = 0;
    DIR *d = opendir(t);
    if (d) {
        struct dirent *e;
        while ((e = readdir(d))) {
            if (!strcmp(e->d_name, "clear_refs")) seen |= 1;
            if (!strcmp(e->d_name, "auxv")) seen |= 2;
            if (!strcmp(e->d_name, "personality")) seen |= 4;
            if (!strcmp(e->d_name, "timerslack_ns") || !strcmp(e->d_name, "coredump_filter") ||
                !strcmp(e->d_name, "autogroup") || !strcmp(e->d_name, "map_files") ||
                !strcmp(e->d_name, "timens_offsets"))
                seen |= 8;
        }
        closedir(d);
    }
    snprintf(p, sizeof p, "%s/timerslack_ns", t);
    int tm = pe_mode(p);
    snprintf(p, sizeof p, "%s/clear_refs", t);
    int cm = pe_mode(p);
    B40_CHK(seen == 7 && tm == -ENOENT && cm == 0100200, "task dir seen=%d timerslack=%d clear_refs=%o; ", seen, tm, cm);
    /* an unprivileged task opens its own 0400 and 0600 files, not root's */
    pid_t parent = getpid();
    pid_t cp = fork();
    if (cp == 0) {
        int bad = 0;
        if (setresgid(65534, 65534, 65534) || setresuid(65534, 65534, 65534)) _exit(64);
        prctl(PR_SET_DUMPABLE, 1);
        unsigned char cb[64];
        if (pe_read("/proc/self/auxv", cb, sizeof cb) <= 0) bad |= 1;
        if (pe_read("/proc/self/personality", cb, sizeof cb) != 9) bad |= 2;
        int mf = open("/proc/self/mem", O_RDWR);
        if (mf < 0) bad |= 4; else close(mf);
        char pp[64];
        snprintf(pp, sizeof pp, "/proc/%d/auxv", parent);
        if (pe_read(pp, cb, sizeof cb) != -EACCES) bad |= 8;
        snprintf(pp, sizeof pp, "/proc/%d/personality", parent);
        if (pe_read(pp, cb, sizeof cb) != -EACCES) bad |= 16;
        _exit(bad);
    }
    int cst = 0;
    waitpid(cp, &cst, 0);
    B40_CHK(WIFEXITED(cst) && WEXITSTATUS(cst) == 0, "unprivileged bits=%d (1 own auxv, 2 own personality, 4 own mem rw, 8 root auxv, 16 root personality); ",
            WIFEXITED(cst) ? WEXITSTATUS(cst) : -1);
    report_case("proc_pid_entries", ok, det);
}

/* /proc/<pid>/clear_refs: clear_refs_write() reads at most 12 bytes as a C
 * string, strips white space, takes kstrtoint() types 1 to 5, and 5 resets
 * VmHWM to the resident set; no read; soft-dirty stays clear on arm64. */
static long pe_hwm(void) {
    static char b[4096];
    long n = pe_read("/proc/self/status", (unsigned char *)b, sizeof b - 1);
    if (n <= 0) return -1;
    b[n] = 0;
    char *h = strstr(b, "VmHWM:");
    return h ? strtol(h + 6, NULL, 10) : -2;
}
static void case_proc_clear_refs(void) {
    char det[512] = "";
    int dl = 0, ok = 1;
    static const struct { const char *s; int len; int want; } wr[] = {
        {"4", 2, 2}, {" 3\n", 3, 3}, {"+2", 2, 2}, {"-1", 2, -EINVAL}, {"x", 1, -EINVAL}, {"1x", 2, -EINVAL},
        {"1           x", 13, 12}, {"05", 2, 2}, {"0x1", 3, -EINVAL}, {"1\n\n", 3, 3}, {"99999999999", 11, -ERANGE},
        {"0", 1, -EINVAL}, {"6", 1, -EINVAL},
    };
    int fd = open("/proc/self/clear_refs", O_WRONLY);
    B40_CHK(fd >= 0, "open errno=%d; ", fd < 0 ? errno : 0);
    for (unsigned i = 0; fd >= 0 && i < sizeof wr / sizeof wr[0]; i++) {
        errno = 0;
        long r = write(fd, wr[i].s, wr[i].len);
        long got = r < 0 ? -errno : r;
        B40_CHK(got == wr[i].want, "write #%u=%ld want %d; ", i, got, wr[i].want);
    }
    if (fd >= 0) close(fd);
    fd = open("/proc/self/clear_refs", O_RDWR);
    char c;
    errno = 0;
    long rr = fd >= 0 ? read(fd, &c, 1) : -2;
    B40_CHK(fd >= 0 && rr == -1 && errno == EINVAL, "read fd=%d r=%ld errno=%d; ", fd, rr, errno);
    if (fd >= 0) close(fd);
    size_t len = 64 << 20;
    char *m = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    for (size_t i = 0; m != MAP_FAILED && i < len; i += 4096) m[i] = 1;
    long h0 = pe_hwm();
    if (m != MAP_FAILED) munmap(m, len);
    fd = open("/proc/self/clear_refs", O_WRONLY);
    long w5 = fd >= 0 ? write(fd, "5", 1) : -2;
    if (fd >= 0) close(fd);
    long h1 = pe_hwm();
    B40_CHK(h0 >= 65536 && w5 == 1 && h1 >= 0 && h1 < h0 - 32768, "VmHWM touched=%ld after5=%ld w5=%ld; ", h0, h1, w5);
    char *pg = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    pg[0] = 1;
    fd = open("/proc/self/clear_refs", O_WRONLY);
    if (fd >= 0) { write(fd, "4", 2); close(fd); }
    pg[0] = 2;
    uint64_t ent = 0;
    int pm = open("/proc/self/pagemap", O_RDONLY);
    long pr = pm >= 0 ? pread(pm, &ent, 8, ((uintptr_t)pg / 4096) * 8) : -1;
    if (pm >= 0) close(pm);
    B40_CHK(pr == 8 && (ent >> 63 & 1) && !(ent >> 55 & 1), "pagemap r=%ld present=%d soft_dirty=%d; ", pr, (int)(ent >> 63 & 1), (int)(ent >> 55 & 1));
    munmap(pg, 4096);
    report_case("proc_clear_refs", ok, det);
}

/* /proc/<pid>/stat's code, data, brk, argument and environment addresses
 * (fields 26, 27, 45 to 51), and PR_SET_MM_MAP: it needs no capability,
 * takes those fields back, refuses one below mmap_min_addr, and sets the
 * auxiliary vector; a single field takes CAP_SYS_RESOURCE. */
static int pe_stat_fields(unsigned long f[53]) {
    static char st[2048];
    long sn = pe_read("/proc/self/stat", (unsigned char *)st, sizeof st - 1);
    if (sn <= 0) return 0;
    st[sn] = 0;
    char *q = strrchr(st, ')');
    if (!q) return 0;
    q += 2;
    memset(f, 0, 53 * sizeof f[0]);
    /* field 3 is the state letter */
    if (*q) q++;
    while (*q == ' ') q++;
    int k = 4;
    while (*q && *q != '\n' && k < 53) {
        f[k++] = strtoul(q, &q, 10);
        while (*q == ' ') q++;
    }
    return k;
}
static int pe_first_phdrs(struct dl_phdr_info *info, size_t size, void *arg) {
    unsigned long *xb = arg;
    unsigned long sc = ~0UL, ec = 0, sd = 0, ed = 0;
    (void)size;
    for (int i = 0; i < info->dlpi_phnum; i++) {
        const ElfW(Phdr) *ph = &info->dlpi_phdr[i];
        if (ph->p_type != PT_LOAD) continue;
        unsigned long k = ph->p_vaddr;
        if ((ph->p_flags & PF_X) && k < sc) sc = k;
        if (sd < k) sd = k;
        k = ph->p_vaddr + ph->p_filesz;
        if ((ph->p_flags & PF_X) && ec < k) ec = k;
        if (ed < k) ed = k;
    }
    xb[0] = sc + info->dlpi_addr; xb[1] = ec + info->dlpi_addr;
    xb[2] = sd + info->dlpi_addr; xb[3] = ed + info->dlpi_addr; xb[4] = 1;
    return 1; /* the main program comes first */
}
static void case_prctl_mm_map_and_stat(void) {
    char det[512] = "";
    int dl = 0, ok = 1;
    extern char **environ;
    unsigned long f[53];
    int k = pe_stat_fields(f);
    unsigned long code = (unsigned long)&case_prctl_mm_map_and_stat;
    B40_CHK(k >= 53 && f[26] <= code && code < f[27], "code %lx not in %lx-%lx; ", code, f[26], f[27]);
    /* load_elf_binary(): the lowest executable PT_LOAD starts the code, the
     * highest PT_LOAD the data, file ends close them */
    unsigned long xb[5] = {0};
    dl_iterate_phdr(pe_first_phdrs, xb);
    B40_CHK(xb[4] && f[26] == xb[0] && f[27] == xb[1] && f[45] == xb[2] && f[46] == xb[3],
            "bounds %lx %lx %lx %lx want %lx %lx %lx %lx; ", f[26], f[27], f[45], f[46], xb[0], xb[1], xb[2], xb[3]);
    B40_CHK(f[47] >= f[46] && f[47] <= (unsigned long)sbrk(0), "start_brk %lx end_data %lx brk %lx; ", f[47], f[46], (unsigned long)sbrk(0));
    B40_CHK(f[48] && f[48] < f[49] && f[50] == f[49] && f[51] > f[50], "arg %lx-%lx env %lx-%lx; ", f[48], f[49], f[50], f[51]);
    B40_CHK(!environ[0] || (unsigned long)environ[0] == f[50], "environ[0] %lx env_start %lx; ", (unsigned long)environ[0], f[50]);
    struct prctl_mm_map mm;
    memset(&mm, 0, sizeof mm);
    mm.start_code = f[26]; mm.end_code = f[27]; mm.start_stack = f[28];
    mm.start_data = f[45]; mm.end_data = f[46]; mm.start_brk = f[47]; mm.brk = (unsigned long)sbrk(0);
    mm.arg_start = f[48]; mm.arg_end = f[49]; mm.env_start = f[50]; mm.env_end = f[51];
    mm.exe_fd = (unsigned)-1;
    unsigned long av[6] = {AT_PAGESZ, 4096, AT_EGID, 5, 0, 0};
    unsigned long sav[128];
    long sn = pe_read("/proc/self/auxv", (unsigned char *)sav, sizeof sav);
    pid_t cp = fork();
    if (cp == 0) {
        /* unprivileged: the map works, a single field does not */
        int bad = 0;
        if (setresgid(65534, 65534, 65534) || setresuid(65534, 65534, 65534)) _exit(64);
        prctl(PR_SET_DUMPABLE, 1);
        if (prctl(PR_SET_MM, PR_SET_MM_MAP, (unsigned long)&mm, sizeof mm, 0)) bad |= 1;
        errno = 0;
        if (prctl(PR_SET_MM, PR_SET_MM_START_BRK, mm.start_brk, 0, 0) == 0 || errno != EPERM) bad |= 2;
        _exit(bad);
    }
    int cst = 0;
    waitpid(cp, &cst, 0);
    B40_CHK(WIFEXITED(cst) && WEXITSTATUS(cst) == 0, "unprivileged bits=%d (1 map, 2 single); ", WIFEXITED(cst) ? WEXITSTATUS(cst) : -1);
    /* a single field sets only its own: 5 start_stack, 6 start_brk, 7 brk */
    unsigned long brk0 = (unsigned long)syscall(SYS_brk, 0);
    unsigned long s1[53];
    int rs = prctl(PR_SET_MM, PR_SET_MM_START_STACK, f[28] + 16, 0, 0);
    pe_stat_fields(s1);
    unsigned long b1 = (unsigned long)syscall(SYS_brk, 0);
    B40_CHK(rs == 0 && s1[28] == f[28] + 16 && s1[47] == f[47] && b1 == brk0, "start_stack r=%d stack=%lx start_brk=%lx brk=%lx; ", rs, s1[28], s1[47], b1);
    prctl(PR_SET_MM, PR_SET_MM_START_STACK, f[28], 0, 0);
    rs = prctl(PR_SET_MM, PR_SET_MM_START_BRK, f[47] - 4096, 0, 0);
    pe_stat_fields(s1);
    b1 = (unsigned long)syscall(SYS_brk, 0);
    B40_CHK(rs == 0 && s1[47] == f[47] - 4096 && s1[28] == f[28] && b1 == brk0, "start_brk r=%d start_brk=%lx stack=%lx brk=%lx; ", rs, s1[47], s1[28], b1);
    prctl(PR_SET_MM, PR_SET_MM_START_BRK, f[47], 0, 0);
    rs = prctl(PR_SET_MM, PR_SET_MM_BRK, brk0 + 4096, 0, 0);
    pe_stat_fields(s1);
    b1 = (unsigned long)syscall(SYS_brk, 0);
    B40_CHK(rs == 0 && b1 == brk0 + 4096 && s1[47] == f[47] && s1[28] == f[28], "brk r=%d brk=%lx start_brk=%lx stack=%lx; ", rs, b1, s1[47], s1[28]);
    prctl(PR_SET_MM, PR_SET_MM_BRK, brk0, 0, 0);
    struct prctl_mm_map low = mm;
    low.start_code = 4096;
    errno = 0;
    int r = prctl(PR_SET_MM, PR_SET_MM_MAP, (unsigned long)&low, sizeof low, 0);
    B40_CHK(r == -1 && errno == EINVAL, "below mmap_min_addr r=%d errno=%d; ", r, errno);
    struct prctl_mm_map rev = mm;
    rev.arg_end = rev.arg_start - 1;
    errno = 0;
    r = prctl(PR_SET_MM, PR_SET_MM_MAP, (unsigned long)&rev, sizeof rev, 0);
    B40_CHK(r == -1 && errno == EINVAL, "arg_end below arg_start r=%d errno=%d; ", r, errno);
    mm.auxv = (__u64 *)av;
    mm.auxv_size = sizeof av;
    r = prctl(PR_SET_MM, PR_SET_MM_MAP, (unsigned long)&mm, sizeof mm, 0);
    unsigned long w2[16];
    long n2 = pe_read("/proc/self/auxv", (unsigned char *)w2, sizeof w2);
    B40_CHK(r == 0 && n2 == 48 && !memcmp(w2, av, 48), "map auxv r=%d errno=%d n=%ld; ", r, r ? errno : 0, n2);
    unsigned long g[53];
    pe_stat_fields(g);
    B40_CHK(g[26] == f[26] && g[27] == f[27] && g[45] == f[45] && g[47] == f[47] && g[48] == f[48] && g[51] == f[51],
            "stat after map changed; ");
    if (sn > 0) prctl(PR_SET_MM, PR_SET_MM_AUXV, (unsigned long)sav, sn, 0);
    report_case("prctl_mm_map_and_stat", ok, det);
}

/* SO_BUF_LOCK (72) reads and writes sk_userlocks' two buffer locks, which
 * SO_SNDBUF and SO_RCVBUF set and an accepted socket inherits (CRIU's kerndat
 * refuses any error but ENOPROTOOPT). A SOL_SOCKET option the kernel does not
 * know is ENOPROTOOPT for every family. */
static int sb_get(int s, int opt, int *v) {
    socklen_t l = sizeof(*v);
    errno = 0;
    return getsockopt(s, SOL_SOCKET, opt, v, &l) ? -errno : 0;
}
static void case_so_buf_lock(void) {
    char det[512] = "";
    int dl = 0, ok = 1, v = -1, r;
    int s = socket(AF_INET, SOCK_DGRAM, 0);
    r = sb_get(s, 72, &v);
    B40_CHK(r == 0 && v == 0, "fresh r=%d v=%d; ", r, v);
    int sz = 65536;
    setsockopt(s, SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    v = -1; r = sb_get(s, 72, &v);
    B40_CHK(r == 0 && v == 1, "after_sndbuf r=%d v=%d; ", r, v);
    setsockopt(s, SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
    v = -1; r = sb_get(s, 72, &v);
    B40_CHK(r == 0 && v == 3, "after_rcvbuf r=%d v=%d; ", r, v);
    int x = 0;
    errno = 0; r = setsockopt(s, SOL_SOCKET, 72, &x, sizeof x) ? -errno : 0;
    v = -1; sb_get(s, 72, &v);
    B40_CHK(r == 0 && v == 0, "set0 r=%d now=%d; ", r, v);
    x = 4;
    errno = 0; r = setsockopt(s, SOL_SOCKET, 72, &x, sizeof x) ? -errno : 0;
    B40_CHK(r == -EINVAL, "set4 r=%d; ", r);
    x = 2;
    errno = 0; r = setsockopt(s, SOL_SOCKET, 72, &x, sizeof x) ? -errno : 0;
    v = -1; sb_get(s, 72, &v);
    B40_CHK(r == 0 && v == 2, "set2 r=%d now=%d; ", r, v);
    errno = 0; r = setsockopt(s, SOL_SOCKET, 72, &x, 2) ? -errno : 0;
    B40_CHK(r == -EINVAL, "short r=%d; ", r);
    close(s);
    static const int kinds[][2] = {{AF_INET, SOCK_DGRAM}, {AF_INET, SOCK_STREAM}, {AF_INET6, SOCK_DGRAM}, {AF_UNIX, SOCK_STREAM}};
    for (unsigned k = 0; k < sizeof kinds / sizeof kinds[0]; k++) {
        int u = socket(kinds[k][0], kinds[k][1], 0);
        char b[64];
        socklen_t bl = sizeof b;
        errno = 0; int g32 = getsockopt(u, SOL_SOCKET, 32, b, &bl) ? errno : 0;
        bl = sizeof b;
        errno = 0; int g999 = getsockopt(u, SOL_SOCKET, 999, b, &bl) ? errno : 0;
        B40_CHK(u >= 0 && g32 == ENOPROTOOPT && g999 == ENOPROTOOPT, "unknown fam=%d type=%d get32=%d get999=%d; ", kinds[k][0], kinds[k][1], g32, g999);
        if (u >= 0) close(u);
    }
    /* accept() copies the listener's locks; lo may start down */
    int ctl = socket(AF_INET, SOCK_DGRAM, 0);
    struct ifreq ifr;
    memset(&ifr, 0, sizeof ifr);
    strcpy(ifr.ifr_name, "lo");
    if (ctl >= 0 && ioctl(ctl, SIOCGIFFLAGS, &ifr) == 0 && !(ifr.ifr_flags & IFF_UP)) {
        ifr.ifr_flags |= IFF_UP;
        ioctl(ctl, SIOCSIFFLAGS, &ifr);
    }
    if (ctl >= 0) close(ctl);
    for (int mode = 0; mode < 3; mode++) {
        int ls = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0);
        if (mode == 1) setsockopt(ls, SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
        if (mode == 2) { int two = 2; setsockopt(ls, SOL_SOCKET, 72, &two, sizeof two); }
        struct sockaddr_in a = {.sin_family = AF_INET};
        a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        socklen_t al = sizeof a;
        int br = bind(ls, (struct sockaddr *)&a, sizeof a);
        getsockname(ls, (struct sockaddr *)&a, &al);
        int lr = listen(ls, 1);
        int c = socket(AF_INET, SOCK_STREAM, 0);
        int cr = connect(c, (struct sockaddr *)&a, sizeof a);
        struct pollfd p = {.fd = ls, .events = POLLIN};
        int pr = poll(&p, 1, 2000);
        int as = pr > 0 ? accept(ls, NULL, NULL) : -1;
        v = -1;
        if (as >= 0) sb_get(as, 72, &v);
        int want = mode == 0 ? 0 : mode == 1 ? 1 : 2;
        B40_CHK(br == 0 && lr == 0 && cr == 0 && as >= 0 && v == want, "accept mode=%d bind=%d listen=%d connect=%d poll=%d accepted=%d locks=%d want %d; ", mode, br, lr, cr, pr, as >= 0, v, want);
        if (as >= 0) close(as);
        close(c);
        close(ls);
    }
    report_case("so_buf_lock", ok, det);
}

/* prepare_signal(): SIGCONT ends a stop when it is sent, whatever the mask,
 * including a stop whose signal was dequeued but not yet acted on; a stop
 * signal drops a pending SIGCONT, and SIGCONT drops pending stop signals.
 * pidfd_test's recycled-pid test sends SIGSTOP and SIGCONT back to back to a
 * child inside glibc's fork, with every signal blocked. */
static unsigned long sc_shdpnd(pid_t p) {
    char path[64], l[256];
    snprintf(path, sizeof path, "/proc/%d/status", p);
    FILE *f = fopen(path, "r");
    unsigned long v = ~0UL;
    if (!f) return v;
    while (fgets(l, sizeof l, f))
        if (!strncmp(l, "ShdPnd:", 7)) v = strtoul(l + 7, NULL, 16);
    fclose(f);
    return v;
}
static int sc_reap(pid_t c, int ms) {
    int st;
    for (int i = 0; i < ms; i++) {
        if (waitpid(c, &st, WNOHANG) == c) return 1;
        usleep(1000);
    }
    return 0;
}
static void *sc_idle_thread(void *a) {
    (void)a;
    for (;;) pause();
    return NULL;
}
static void case_sigcont_at_send(void) {
    char det[512] = "";
    int dl = 0, ok = 1, st;
    const unsigned long cont = 1UL << (SIGCONT - 1), tstp = 1UL << (SIGTSTP - 1);
    int pf[2];
    if (pipe(pf) == 0) {
        pid_t c = fork();
        if (!c) {
            sigset_t all;
            sigfillset(&all);
            sigprocmask(SIG_BLOCK, &all, NULL);
            char x;
            read(pf[0], &x, 1);
            _exit(0);
        }
        usleep(50000);
        kill(c, SIGCONT);
        usleep(20000);
        unsigned long p1 = sc_shdpnd(c);
        kill(c, SIGSTOP);
        waitpid(c, &st, WUNTRACED);
        unsigned long p2 = sc_shdpnd(c);
        kill(c, SIGTSTP);
        usleep(20000);
        unsigned long p3 = sc_shdpnd(c);
        kill(c, SIGCONT);
        usleep(20000);
        unsigned long p4 = sc_shdpnd(c);
        B40_CHK((p1 & cont) && !(p2 & cont) && (p3 & tstp) && !(p3 & cont) && (p4 & cont) && !(p4 & tstp),
                "pending after_cont=%#lx after_stop=%#lx after_tstp=%#lx after_cont2=%#lx; ", p1, p2, p3, p4);
        write(pf[1], "x", 1);
        if (!sc_reap(c, 2000)) { kill(c, SIGKILL); waitpid(c, &st, 0); }
        close(pf[0]);
        close(pf[1]);
    }
    /* blk 0: nothing blocked; 1: every signal blocked; 2: a second thread */
    for (int blk = 0; blk < 3; blk++) {
        int stuck = 0, n = 400, i;
        for (i = 0; i < n && stuck < 2; i++) {
            if (pipe(pf)) break;
            pid_t c = fork();
            if (!c) {
                sigset_t all;
                sigfillset(&all);
                if (blk == 1) sigprocmask(SIG_BLOCK, &all, NULL);
                if (blk == 2) {
                    pthread_t th;
                    pthread_create(&th, NULL, sc_idle_thread, NULL);
                }
                close(pf[1]);
                char x;
                while (read(pf[0], &x, 1) < 0) {}
                _exit(0);
            }
            close(pf[0]);
            if (i & 1) usleep(i % 7 * 10);
            kill(c, SIGSTOP);
            kill(c, SIGCONT);
            close(pf[1]);
            if (!sc_reap(c, 1000)) {
                stuck++;
                kill(c, SIGKILL);
                waitpid(c, &st, 0);
            }
        }
        B40_CHK(stuck == 0 && i == n, "race blocked=%d stuck=%d after %d; ", blk, stuck, i);
    }
    report_case("sigcont_at_send", ok, det);
}

/* Batch 46. */
static long gs_now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec * 1000L + ts.tv_nsec / 1000000L; }
static int gs_wait(pid_t c, int *st, int flags, int ms) {
    long end = gs_now_ms() + ms;
    for (;;) {
        pid_t w = waitpid(c, st, flags | WNOHANG);
        if (w == c) return 1;
        if (w < 0) return -1;
        if (gs_now_ms() >= end) return 0;
        usleep(1000);
    }
}
static char gs_state(pid_t pid, pid_t tid) {
    char path[64], b[256];
    snprintf(path, sizeof path, "/proc/%d/task/%d/stat", pid, tid);
    int fd = open(path, O_RDONLY);
    if (fd < 0) return '?';
    int n = read(fd, b, sizeof b - 1);
    close(fd);
    if (n <= 0) return '?';
    b[n] = 0;
    char *q = strrchr(b, ')');
    return q && q[1] ? q[2] : '?';
}
static void gs_reap_traced(pid_t c) {
    int st;
    kill(c, SIGKILL);
    for (int i = 0; i < 20; i++) {
        if (gs_wait(c, &st, __WALL, 500) != 1) break;
        if (WIFEXITED(st) || WIFSIGNALED(st)) break;
        ptrace(PTRACE_CONT, c, 0, 0);
    }
}
static volatile long gs_spin;
static void *gs_spinner(void *a) { (void)a; for (;;) gs_spin++; return NULL; }

/* A traced process's group stop is a stop its tracer sees (do_jobctl_trap()):
 * WSTOPSIG SIGSTOP in state 't', SIGCHLD with CLD_STOPPED, no siginfo
 * (PTRACE_GETSIGINFO and PTRACE_SETSIGINFO are EINVAL), and the signal the
 * tracer resumes with is dropped. A tracer that is the parent gets one report.
 * An untraced sibling thread stays stopped after the tracer resumes the traced
 * thread, until SIGCONT (p82.c). */
static void case_ptrace_group_stop(void) {
    char det[640] = "";
    int dl = 0, ok = 1, st;
    sigset_t chld, old;
    sigemptyset(&chld);
    sigaddset(&chld, SIGCHLD);
    sigprocmask(SIG_BLOCK, &chld, &old);
    pid_t c = fork();
    if (!c) {
        setpgid(0, 0);
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        raise(SIGUSR1);
        _exit(7);
    }
    siginfo_t si;
    struct timespec z = {0, 0}, w200 = {0, 200000000};
    int r1 = gs_wait(c, &st, 0, 2000);
    int s1 = (r1 == 1 && WIFSTOPPED(st)) ? WSTOPSIG(st) : -1;
    while (sigtimedwait(&chld, &si, &z) > 0) {}
    ptrace(PTRACE_CONT, c, 0, (void *)(long)SIGSTOP);
    int r2 = gs_wait(c, &st, 0, 2000);
    int s2 = (r2 == 1 && WIFSTOPPED(st)) ? WSTOPSIG(st) : -1, hi = r2 == 1 ? (st >> 16) : -1;
    char stt = gs_state(c, c);
    int code = -1, sts = -1;
    if (sigtimedwait(&chld, &si, &w200) > 0) { code = si.si_code; sts = si.si_status; }
    int again = waitpid(c, &st, WUNTRACED | WNOHANG);
    siginfo_t gi;
    memset(&gi, 0, sizeof gi);
    errno = 0;
    long g = ptrace(PTRACE_GETSIGINFO, c, 0, &gi);
    int ge = g < 0 ? errno : 0;
    errno = 0;
    long ss = ptrace(PTRACE_SETSIGINFO, c, 0, &gi);
    int se = ss < 0 ? errno : 0;
    ptrace(PTRACE_CONT, c, 0, (void *)(long)SIGUSR2);
    int r3 = gs_wait(c, &st, 0, 2000);
    int ended = r3 == 1 && WIFEXITED(st) && WEXITSTATUS(st) == 7;
    B40_CHK(s1 == SIGUSR1 && s2 == SIGSTOP && hi == 0 && stt == 't',
            "trap: first=%d second=%d high=%d state=%c; ", s1, s2, hi, stt);
    B40_CHK(code == CLD_STOPPED && sts == SIGSTOP, "sigchld code=%d status=%d; ", code, sts);
    B40_CHK(again == 0, "second report=%d; ", again);
    B40_CHK(g == -1 && ge == EINVAL && ss == -1 && se == EINVAL, "getsiginfo=%ld/%d setsiginfo=%ld/%d; ", g, ge, ss, se);
    B40_CHK(ended, "resume with SIGUSR2: r=%d st=%#x; ", r3, st);
    if (!ended) gs_reap_traced(c);
    while (sigtimedwait(&chld, &si, &z) > 0) {}
    sigprocmask(SIG_SETMASK, &old, NULL);

    int pf[2];
    if (pipe(pf) == 0) {
        c = fork();
        if (!c) {
            close(pf[0]);
            setpgid(0, 0);
            ptrace(PTRACE_TRACEME, 0, 0, 0);
            pthread_t th;
            pthread_create(&th, NULL, gs_spinner, NULL);
            pid_t sib = 0;
            for (int k = 0; k < 200 && !sib; k++) {
                char path[64];
                for (pid_t q = getpid() + 1; q < getpid() + 64; q++) {
                    snprintf(path, sizeof path, "/proc/self/task/%d", q);
                    if (access(path, F_OK) == 0) { sib = q; break; }
                }
                if (!sib) usleep(1000);
            }
            write(pf[1], &sib, sizeof sib);
            raise(SIGUSR1);
            char rr = 'r';
            write(pf[1], &rr, 1);
            for (;;) pause();
        }
        close(pf[1]);
        pid_t sib = 0;
        read(pf[0], &sib, sizeof sib);
        int b1 = gs_wait(c, &st, __WALL, 2000);
        int t1 = (b1 == 1 && WIFSTOPPED(st)) ? WSTOPSIG(st) : -1;
        ptrace(PTRACE_CONT, c, 0, (void *)(long)SIGSTOP);
        int b2 = gs_wait(c, &st, __WALL, 2000);
        int t2 = (b2 == 1 && WIFSTOPPED(st)) ? WSTOPSIG(st) : -1;
        usleep(100000);
        char m1 = gs_state(c, c), q1 = gs_state(c, sib);
        ptrace(PTRACE_CONT, c, 0, 0);
        struct pollfd pfd = {pf[0], POLLIN, 0};
        int resumed = poll(&pfd, 1, 2000) == 1;
        char x;
        if (resumed) read(pf[0], &x, 1);
        usleep(100000);
        char m2 = gs_state(c, c), q2 = gs_state(c, sib);
        kill(c, SIGCONT);
        usleep(100000);
        char q3 = gs_state(c, sib);
        B40_CHK(sib > 0 && t1 == SIGUSR1 && t2 == SIGSTOP && m1 == 't' && q1 == 'T' && resumed
                    && m2 != 't' && m2 != 'T' && q2 == 'T' && q3 != 'T',
                "threads: sib=%d first=%d second=%d trapped main=%c sib=%c resumed=%d main=%c sib=%c after_cont sib=%c; ",
                (int)sib, t1, t2, m1, q1, resumed, m2, q2, q3);
        gs_reap_traced(c);
        close(pf[0]);
    }
    report_case("ptrace_group_stop", ok, det);
}

/* A tracer that exits detaches its tracees (exit_ptrace()), so a tracee never
 * stays in a ptrace stop for a tracer that is gone, even one it was entering
 * as the tracer exited. Mode 0: the tracer resumes with PTRACE_SYSCALL and
 * exits; mode 1, as seccomp_bpf's fixture: the tracee sends the tracer
 * SIGUSR1 and the tracer leaves its wait loop. Busy tasks compete (p84.c). */
#define TE_TRIES 160
struct te_shm { volatile long cnt; volatile int delay; volatile int tracer; volatile int mode; };
static volatile sig_atomic_t te_running = 1;
static void te_usr1(int s) { (void)s; te_running = 0; }
static void case_ptrace_tracer_exit(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    struct te_shm *m = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { report_case("ptrace_tracer_exit", 0, "mmap failed"); return; }
    pid_t sp[4];
    for (int s = 0; s < 4; s++) if (!(sp[s] = fork())) { for (;;) {} }
    int stuck[2] = {0, 0}, tries = TE_TRIES, i;
    for (i = 0; i < tries && stuck[0] + stuck[1] < 2; i++) {
        int mode = i & 1;
        m->cnt = 0;
        m->delay = (i / 2) % 200 * 20;
        m->tracer = 0;
        m->mode = mode;
        int pf[2];
        if (pipe(pf)) break;
        pid_t c = fork();
        if (!c) {
            prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY, 0, 0, 0);
            close(pf[0]);
            char x = 'x';
            write(pf[1], &x, 1);
            close(pf[1]);
            long after = 0;
            for (;;) {
                for (volatile int j = 0; j < m->delay; j++) {}
                getppid();
                m->cnt++;
                if (m->mode == 1 && m->tracer && ++after == 3) kill(m->tracer, SIGUSR1);
            }
        }
        close(pf[1]);
        char x;
        read(pf[0], &x, 1);
        close(pf[0]);
        pid_t r = fork();
        if (!r) {
            struct sigaction sa;
            memset(&sa, 0, sizeof sa);
            sa.sa_handler = te_usr1;
            sigaction(SIGUSR1, &sa, NULL);
            int st;
            if (ptrace(PTRACE_SEIZE, c, 0, PTRACE_O_TRACESYSGOOD) != 0) _exit(2);
            if (ptrace(PTRACE_INTERRUPT, c, 0, 0) != 0) _exit(3);
            if (waitpid(c, &st, __WALL) != c) _exit(4);
            m->tracer = getpid();
            ptrace(PTRACE_SYSCALL, c, 0, 0);
            if (mode == 0) _exit(0);
            while (te_running) {
                if (waitpid(c, &st, __WALL) != c) continue;
                if (WIFEXITED(st) || WIFSIGNALED(st)) _exit(0);
                ptrace(PTRACE_SYSCALL, c, 0, 0);
            }
            _exit(0);
        }
        int st;
        if (gs_wait(r, &st, 0, 3000) != 1) {
            dl += snprintf(det + dl, dl < (int)sizeof det ? sizeof det - dl : 0, "tracer hung try=%d mode=%d; ", i, mode);
            kill(r, SIGKILL);
            waitpid(r, &st, 0);
        }
        usleep(20000);
        long a = m->cnt;
        usleep(40000);
        long b = m->cnt;
        if (a == b) {
            stuck[mode]++;
            dl += snprintf(det + dl, dl < (int)sizeof det ? sizeof det - dl : 0, "stuck try=%d mode=%d state=%c; ", i, mode, gs_state(c, c));
        }
        kill(c, SIGKILL);
        waitpid(c, &st, 0);
    }
    for (int s = 0; s < 4; s++) { kill(sp[s], SIGKILL); waitpid(sp[s], NULL, 0); }
    munmap((void *)m, 4096);
    ok = stuck[0] + stuck[1] == 0;
    dl += snprintf(det + dl, dl < (int)sizeof det ? sizeof det - dl : 0, "tries=%d", i);
    report_case("ptrace_tracer_exit", ok, det);
}

/* The job-control stop signals do nothing in an orphaned process group;
 * SIGSTOP always stops (get_signal()). An exit that orphans a process group
 * with a stopped member sends it SIGHUP and then SIGCONT (kill_orphaned_pgrp();
 * p83.c). */
static int op_hup_fd;
static void op_on_hup(int s) { (void)s; char x = 'H'; write(op_hup_fd, &x, 1); }
static void case_orphaned_pgrp(void) {
    char det[512] = "";
    int dl = 0, ok = 1, st;
    /* Linked: own group, parent in another group of the session. */
    pid_t c = fork();
    if (!c) { setpgid(0, 0); raise(SIGTSTP); _exit(7); }
    int r = gs_wait(c, &st, WUNTRACED, 1000);
    int linked_stop = r == 1 && WIFSTOPPED(st) && WSTOPSIG(st) == SIGTSTP;
    kill(c, SIGKILL);
    kill(c, SIGCONT);
    waitpid(c, &st, 0);
    /* Orphaned: a new session's leader and its child, in one group. */
    int pr[2];
    int orph_ok = 0, orph_code = -1;
    if (pipe(pr) == 0) {
        pid_t m = fork();
        if (!m) {
            close(pr[0]);
            setsid();
            pid_t k = fork();
            if (!k) {
                raise(SIGTSTP);
                raise(SIGTTIN);
                raise(SIGTTOU);
                _exit(7);
            }
            int kst = 0;
            int kr = gs_wait(k, &kst, WUNTRACED, 1000);
            int code = kr != 1 ? 1 : WIFEXITED(kst) ? (WEXITSTATUS(kst) == 7 ? 0 : 2) : WIFSTOPPED(kst) ? 100 + WSTOPSIG(kst) : 3;
            if (kr == 1 && WIFSTOPPED(kst)) { kill(k, SIGKILL); kill(k, SIGCONT); waitpid(k, &kst, 0); }
            write(pr[1], &code, sizeof code);
            _exit(0);
        }
        close(pr[1]);
        if (read(pr[0], &orph_code, sizeof orph_code) == sizeof orph_code) orph_ok = orph_code == 0;
        close(pr[0]);
        waitpid(m, &st, 0);
    }
    B40_CHK(linked_stop, "linked group: TSTP r=%d st=%#x; ", r, st);
    B40_CHK(orph_ok, "orphaned group: TSTP/TTIN/TTOU code=%d (0 ignored, 1xx stopped by xx); ", orph_code);
    /* An exit that orphans a stopped group. */
    int pf[2];
    if (pipe(pf) == 0) {
        pid_t m = fork();
        if (!m) {
            close(pf[0]);
            pid_t k = fork();
            if (!k) {
                op_hup_fd = pf[1];
                signal(SIGHUP, op_on_hup);
                setpgid(0, 0);
                raise(SIGSTOP);
                char x = 'C';
                write(pf[1], &x, 1);
                _exit(0);
            }
            int kst;
            waitpid(k, &kst, WUNTRACED);
            _exit(0);
        }
        close(pf[1]);
        waitpid(m, &st, 0);
        char got[4] = "";
        int g = 0;
        long end = gs_now_ms() + 1500;
        while (gs_now_ms() < end && g < 2) {
            struct pollfd pfd = {pf[0], POLLIN, 0};
            if (poll(&pfd, 1, 100) == 1) {
                char x;
                if (read(pf[0], &x, 1) == 1) got[g++] = x;
                else break;
            }
        }
        close(pf[0]);
        B40_CHK(g == 2 && got[0] == 'H' && got[1] == 'C', "orphaning exit: got=%s; ", g ? got : "nothing");
    }
    report_case("orphaned_pgrp", ok, det);
}

/* /proc/<pid>/task/<tid>/children: "<pid> " for each child the thread forked,
 * oldest first, zombies included until reaped; not in /proc/<pid>/ (CRIU's
 * dump reads it: Track B on b102). */
static void case_task_children(void) {
    char det[512] = "";
    int dl = 0, ok = 1, st;
    char path[96], buf[256], want[128];
    pid_t me = getpid();
    pthread_t th;
    int have_th = pthread_create(&th, NULL, sc_idle_thread, NULL) == 0;
    usleep(20000);
    pid_t c1 = fork();
    if (!c1) { pause(); _exit(0); }
    pid_t c2 = fork();
    if (!c2) { _exit(0); }
    usleep(50000); /* c2 is a zombie */
    snprintf(path, sizeof path, "/proc/%d/task/%d/children", me, me);
    int fd = open(path, O_RDONLY);
    int n = fd >= 0 ? read(fd, buf, sizeof buf - 1) : -1;
    if (fd >= 0) close(fd);
    if (n >= 0) buf[n] = 0; else buf[0] = 0;
    snprintf(want, sizeof want, "%d %d ", c1, c2);
    B40_CHK(n >= 0 && strcmp(buf, want) == 0, "leader: n=%d got='%.100s' want='%.60s'; ", n, buf, want);
    waitpid(c2, &st, 0);
    fd = open(path, O_RDONLY);
    n = fd >= 0 ? read(fd, buf, sizeof buf - 1) : -1;
    if (fd >= 0) close(fd);
    if (n >= 0) buf[n] = 0; else buf[0] = 0;
    snprintf(want, sizeof want, "%d ", c1);
    B40_CHK(n >= 0 && strcmp(buf, want) == 0, "after reap: got='%.100s' want='%.60s'; ", buf, want);
    if (have_th) {
        pid_t sib = 0;
        for (pid_t q = me + 1; q < me + 4096 && !sib; q++) {
            if (q == c1 || q == c2) continue;
            snprintf(path, sizeof path, "/proc/%d/task/%d", me, q);
            if (access(path, F_OK) == 0) sib = q;
        }
        snprintf(path, sizeof path, "/proc/%d/task/%d/children", me, sib);
        fd = open(path, O_RDONLY);
        n = fd >= 0 ? read(fd, buf, sizeof buf - 1) : -1;
        if (fd >= 0) close(fd);
        B40_CHK(sib > 0 && n == 0, "other thread %d: n=%d; ", (int)sib, n);
    }
    snprintf(path, sizeof path, "/proc/%d/children", me);
    errno = 0;
    int pfd = open(path, O_RDONLY);
    B40_CHK(pfd < 0 && errno == ENOENT, "/proc/<pid>/children fd=%d errno=%d; ", pfd, errno);
    if (pfd >= 0) close(pfd);
    snprintf(path, sizeof path, "/proc/%d/task/%d/children", me, me);
    struct stat sb;
    B40_CHK(stat(path, &sb) == 0 && (sb.st_mode & 07777) == 0444, "mode %o; ", sb.st_mode & 07777);
    kill(c1, SIGKILL);
    waitpid(c1, &st, 0);
    report_case("task_children", ok, det);
}

/* A process that exits while its group stop still stands (its tracer
 * resumed it without SIGCONT) does not count as a stopped member of the
 * group its exit orphans, and is not continued: do_group_exit() sets
 * signal->flags = SIGNAL_GROUP_EXIT, which clears SIGNAL_STOP_STOPPED, and
 * prepare_signal() drops what is sent to an exiting group. Its parent, which
 * is not the tracer, gets CLD_STOPPED and then CLD_EXITED, never
 * CLD_CONTINUED. b103 sent its own group SIGHUP and SIGCONT and the parent
 * CLD_CONTINUED (p83.c). */
static void case_ptrace_gstop_exit(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    sigset_t chld, old;
    sigemptyset(&chld);
    sigaddset(&chld, SIGCHLD);
    sigprocmask(SIG_BLOCK, &chld, &old);
    int go[2];
    if (pipe(go) != 0) { report_case("ptrace_gstop_exit", 0, "pipe"); return; }
    pid_t c = fork();
    if (c == 0) {
        setpgid(0, 0);
        prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY, 0, 0, 0);
        close(go[1]);
        char x;
        if (read(go[0], &x, 1) != 1) _exit(3);
        raise(SIGUSR1);
        _exit(7);
    }
    close(go[0]);
    setpgid(c, c);
    int rp[2];
    if (pipe(rp) != 0) { report_case("ptrace_gstop_exit", 0, "pipe"); return; }
    pid_t r = fork();
    if (r == 0) {
        close(rp[0]);
        int st, res = 0;
        if (ptrace(PTRACE_ATTACH, c, 0, 0) != 0) res = 1;
        else if (gs_wait(c, &st, __WALL, 2000) != 1 || !WIFSTOPPED(st)) res = 2;
        else {
            write(go[1], "g", 1);
            ptrace(PTRACE_CONT, c, 0, 0);
            if (gs_wait(c, &st, __WALL, 3000) != 1 || !WIFSTOPPED(st) || WSTOPSIG(st) != SIGUSR1) res = 3;
            else {
                ptrace(PTRACE_CONT, c, 0, (void *)(long)SIGSTOP);
                if (gs_wait(c, &st, __WALL, 2000) != 1 || !WIFSTOPPED(st) || WSTOPSIG(st) != SIGSTOP) res = 4;
                else {
                    usleep(200000);
                    ptrace(PTRACE_CONT, c, 0, 0);
                    if (gs_wait(c, &st, __WALL, 2000) != 1 || !WIFEXITED(st) || WEXITSTATUS(st) != 7) res = 5;
                }
            }
        }
        char b = (char)res;
        write(rp[1], &b, 1);
        _exit(0);
    }
    close(go[1]);
    close(rp[1]);
    int n_stopped = 0, n_cont = 0, n_exit = 0, n_other = 0, done = 0;
    long end = gs_now_ms() + 6000;
    while (gs_now_ms() < end && !done) {
        siginfo_t si;
        struct timespec ts = {0, 5000000};
        if (sigtimedwait(&chld, &si, &ts) > 0 && si.si_pid == c) {
            if (si.si_code == CLD_STOPPED) n_stopped++;
            else if (si.si_code == CLD_CONTINUED) n_cont++;
            else if (si.si_code == CLD_EXITED) n_exit++;
            else n_other++;
        }
        int st;
        if (waitpid(c, &st, WNOHANG) == c) {
            if (WIFEXITED(st) || WIFSIGNALED(st)) done = 1;
        }
    }
    /* a SIGCHLD that came after the reap */
    {
        siginfo_t si;
        struct timespec z = {0, 20000000};
        while (sigtimedwait(&chld, &si, &z) > 0)
            if (si.si_pid == c && si.si_code == CLD_CONTINUED) n_cont++;
    }
    char res = 9;
    if (read(rp[0], &res, 1) != 1) res = 8;
    close(rp[0]);
    int st;
    waitpid(r, &st, 0);
    if (!done) { kill(c, SIGKILL); waitpid(c, &st, 0); }
    sigprocmask(SIG_SETMASK, &old, NULL);
    B40_CHK(res == 0, "tracer step %d failed; ", res);
    B40_CHK(done, "child not reaped; ");
    B40_CHK(n_cont == 0, "parent got CLD_CONTINUED %d time(s); ", n_cont);
    B40_CHK(n_stopped >= 1, "parent got no CLD_STOPPED; ");
    report_case("ptrace_gstop_exit", ok, det);
}

/* /proc/<pid>/timers (show_timer(), CONFIG_CHECKPOINT_RESTORE), which CRIU's
 * dump reads for each process: per timer "ID: <id>", "signal: <signo>/<sigev
 * value as 16 hex digits>", "notify: <signal|none|thread>/<pid|tid>.<pid>",
 * "ClockID: <clock>", newest first; mode 0444; not in task directories; a
 * forked child starts with none. b104 had no such file. */
static int pt_mk(clockid_t c, int notify, int signo, unsigned long val, int tid, int null_sev) {
    struct sigevent sev;
    memset(&sev, 0, sizeof sev);
    sev.sigev_notify = notify;
    sev.sigev_signo = signo;
    sev.sigev_value.sival_ptr = (void *)val;
    sev._sigev_un._tid = tid;
    int id = -1;
    if (syscall(SYS_timer_create, c, null_sev ? NULL : &sev, &id) != 0) return -1;
    return id;
}
static int pt_read(const char *path, char *b, int cap) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -errno;
    int n = read(fd, b, cap - 1);
    close(fd);
    if (n < 0) return -errno;
    b[n] = 0;
    return n;
}
static void case_proc_timers(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    char b[2048], exp[2048];
    int pid = getpid(), tid = (int)syscall(SYS_gettid);
    int n0 = pt_read("/proc/self/timers", b, sizeof b);
    B40_CHK(n0 == 0, "before any timer: %d; ", n0);
    int a = pt_mk(CLOCK_REALTIME, 0, 0, 0, 0, 1);
    int c = pt_mk(CLOCK_MONOTONIC, SIGEV_SIGNAL, SIGUSR1, 0x1234, 0, 0);
    int d = pt_mk(CLOCK_BOOTTIME, SIGEV_NONE, 0, 0xabc, 0, 0);
    int e = pt_mk(CLOCK_REALTIME, SIGEV_SIGNAL | SIGEV_THREAD_ID, SIGRTMIN, 0xdeadbeefcafeUL, tid, 0);
    int f = pt_mk(CLOCK_MONOTONIC, SIGEV_THREAD, SIGUSR2, 0x77, 0, 0);
    syscall(SYS_timer_delete, c);
    int g = pt_mk(CLOCK_TAI, SIGEV_SIGNAL, SIGWINCH, 5, 0, 0);
    int h = pt_mk(CLOCK_PROCESS_CPUTIME_ID, SIGEV_SIGNAL, SIGALRM, 0xffffffffffffffffUL, 0, 0);
    B40_CHK(a >= 0 && c >= 0 && d >= 0 && e >= 0 && f >= 0 && g >= 0 && h >= 0, "timer_create %d %d %d %d %d %d %d; ", a, c, d, e, f, g, h);
    int el = 0;
    /* CLOCK_PROCESS_CPUTIME_ID reads back as PROCESS_CLOCK, -6 */
    el += snprintf(exp + el, sizeof exp - el, "ID: %d\nsignal: %d/%016lx\nnotify: signal/pid.%d\nClockID: %d\n", h, SIGALRM, 0xffffffffffffffffUL, pid, -6);
    el += snprintf(exp + el, sizeof exp - el, "ID: %d\nsignal: %d/%016lx\nnotify: signal/pid.%d\nClockID: %d\n", g, SIGWINCH, 5UL, pid, CLOCK_TAI);
    el += snprintf(exp + el, sizeof exp - el, "ID: %d\nsignal: %d/%016lx\nnotify: thread/pid.%d\nClockID: %d\n", f, SIGUSR2, 0x77UL, pid, CLOCK_MONOTONIC);
    el += snprintf(exp + el, sizeof exp - el, "ID: %d\nsignal: %d/%016lx\nnotify: signal/tid.%d\nClockID: %d\n", e, SIGRTMIN, 0xdeadbeefcafeUL, tid, CLOCK_REALTIME);
    el += snprintf(exp + el, sizeof exp - el, "ID: %d\nsignal: %d/%016lx\nnotify: none/pid.%d\nClockID: %d\n", d, 0, 0xabcUL, pid, CLOCK_BOOTTIME);
    el += snprintf(exp + el, sizeof exp - el, "ID: %d\nsignal: %d/%016lx\nnotify: signal/pid.%d\nClockID: %d\n", a, SIGALRM, (unsigned long)a, pid, CLOCK_REALTIME);
    int n = pt_read("/proc/self/timers", b, sizeof b);
    if (n < 0 || strcmp(b, exp) != 0) {
        ok = 0;
        dl += snprintf(det + dl, dl < (int)sizeof det ? sizeof det - dl : 0, "content n=%d [%.90s]; ", n, n > 0 ? b : "");
    }
    struct stat st;
    B40_CHK(stat("/proc/self/timers", &st) == 0 && (st.st_mode & 07777) == 0444, "mode %o; ", (unsigned)(st.st_mode & 07777));
    char path[64];
    snprintf(path, sizeof path, "/proc/self/task/%d/timers", tid);
    errno = 0;
    int ts = stat(path, &st);
    B40_CHK(ts != 0 && errno == ENOENT, "task timers stat=%d errno=%d; ", ts, errno);
    int pp[2];
    if (pipe(pp) == 0) {
        pid_t k = fork();
        if (k == 0) {
            char cb[256];
            int cn = pt_read("/proc/self/timers", cb, sizeof cb);
            char x = cn == 0 ? 'e' : 'n';
            write(pp[1], &x, 1);
            _exit(0);
        }
        char x = '?';
        read(pp[0], &x, 1);
        int s;
        waitpid(k, &s, 0);
        close(pp[0]);
        close(pp[1]);
        B40_CHK(x == 'e', "forked child's timers not empty (%c); ", x);
    }
    syscall(SYS_timer_delete, a);
    syscall(SYS_timer_delete, d);
    syscall(SYS_timer_delete, e);
    syscall(SYS_timer_delete, f);
    syscall(SYS_timer_delete, g);
    syscall(SYS_timer_delete, h);
    report_case("proc_timers", ok, det);
}

/* The arm64 pointer-authentication regsets, which CRIU's dump reads for each
 * thread (save_pac_keys()) and its restore writes: NT_ARM_PAC_MASK (0x406,
 * bits 54-48, no set: EOPNOTSUPP), NT_ARM_PACA_KEYS (0x407, four 128-bit
 * keys), NT_ARM_PACG_KEYS (0x408), NT_ARM_PAC_ENABLED_KEYS (0x40a, 0xf).
 * Lengths are whole entries and are clamped; a short key write keeps the
 * other keys; a child whose own keys are written back runs on; and
 * PR_PAC_GET_ENABLED_KEYS is 0xf. b105 refused every one with EINVAL. */
static long pr_rs(int req, pid_t c, long type, void *buf, size_t len, size_t *out) {
    struct iovec iov = {buf, len};
    errno = 0;
    long r = ptrace(req, c, (void *)type, &iov);
    if (out) *out = iov.iov_len;
    return r < 0 ? -errno : r;
}
static void case_pac_regsets(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    unsigned long hw = getauxval(AT_HWCAP);
    if (!((hw >> 30) & 1)) { report_case("pac_regsets", 1, "no HWCAP_PACA"); return; }
    errno = 0;
    long ek = prctl(61, 0, 0, 0, 0);
    B40_CHK(ek == 0xf, "PR_PAC_GET_ENABLED_KEYS=%ld errno=%d; ", ek, errno);
    pid_t c = fork();
    if (c == 0) {
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        raise(SIGSTOP);
        for (volatile int i = 0; i < 1000; i++) {}
        _exit(42);
    }
    int st;
    waitpid(c, &st, 0);
    unsigned char b[256], orig[64], og[16], nk[64], p16[16], g[16];
    size_t ol = 0;
    long r;
    memset(b, 0, sizeof b);
    r = pr_rs(PTRACE_GETREGSET, c, 0x406, b, 16, &ol);
    unsigned long dm, im;
    memcpy(&dm, b, 8);
    memcpy(&im, b + 8, 8);
    B40_CHK(r == 0 && ol == 16 && dm == 0x7f000000000000UL && im == 0x7f000000000000UL, "mask r=%ld len=%zu %#lx %#lx; ", r, ol, dm, im);
    r = pr_rs(PTRACE_GETREGSET, c, 0x406, b, 12, &ol);
    B40_CHK(r == -EINVAL, "mask len12 r=%ld; ", r);
    r = pr_rs(PTRACE_GETREGSET, c, 0x406, b, 64, &ol);
    B40_CHK(r == 0 && ol == 16, "mask len64 r=%ld len=%zu; ", r, ol);
    r = pr_rs(PTRACE_SETREGSET, c, 0x406, b, 16, &ol);
    B40_CHK(r == -EOPNOTSUPP, "mask set r=%ld; ", r);
    memset(orig, 0, sizeof orig);
    r = pr_rs(PTRACE_GETREGSET, c, 0x407, orig, 64, &ol);
    int nonzero = 0;
    for (int i = 0; i < 64; i++) nonzero |= orig[i];
    B40_CHK(r == 0 && ol == 64 && nonzero, "paca r=%ld len=%zu nz=%d; ", r, ol, nonzero);
    r = pr_rs(PTRACE_GETREGSET, c, 0x407, b, 8, &ol);
    B40_CHK(r == -EINVAL, "paca len8 r=%ld; ", r);
    r = pr_rs(PTRACE_GETREGSET, c, 0x407, b, 32, &ol);
    B40_CHK(r == 0 && ol == 32 && !memcmp(b, orig, 32), "paca len32 r=%ld len=%zu; ", r, ol);
    r = pr_rs(PTRACE_GETREGSET, c, 0x407, b, 128, &ol);
    B40_CHK(r == 0 && ol == 64, "paca len128 r=%ld len=%zu; ", r, ol);
    memset(og, 0, sizeof og);
    r = pr_rs(PTRACE_GETREGSET, c, 0x408, og, 16, &ol);
    B40_CHK(r == 0 && ol == 16, "pacg r=%ld len=%zu; ", r, ol);
    long en = 0;
    r = pr_rs(PTRACE_GETREGSET, c, 0x40a, &en, 8, &ol);
    B40_CHK(r == 0 && ol == 8 && en == 0xf, "enabled r=%ld val=%#lx; ", r, en);
    for (int i = 0; i < 64; i++) nk[i] = (unsigned char)(i * 7 + 3);
    r = pr_rs(PTRACE_SETREGSET, c, 0x407, nk, 64, &ol);
    pr_rs(PTRACE_GETREGSET, c, 0x407, b, 64, &ol);
    B40_CHK(r == 0 && !memcmp(b, nk, 64), "paca write r=%ld readback=%d; ", r, !memcmp(b, nk, 64));
    memset(p16, 0x5a, sizeof p16);
    size_t wl = 0;
    r = pr_rs(PTRACE_SETREGSET, c, 0x407, p16, 16, &wl);
    pr_rs(PTRACE_GETREGSET, c, 0x407, b, 64, &ol);
    B40_CHK(r == 0 && wl == 16 && !memcmp(b, p16, 16) && !memcmp(b + 16, nk + 16, 48), "paca short write r=%ld len=%zu; ", r, wl);
    memset(g, 0x33, sizeof g);
    r = pr_rs(PTRACE_SETREGSET, c, 0x408, g, 16, &ol);
    pr_rs(PTRACE_GETREGSET, c, 0x408, b, 16, &ol);
    B40_CHK(r == 0 && !memcmp(b, g, 16), "pacg write r=%ld; ", r);
    long e3 = 0x10;
    r = pr_rs(PTRACE_SETREGSET, c, 0x40a, &e3, 8, &ol);
    B40_CHK(r == -EINVAL, "enabled 0x10 r=%ld; ", r);
    r = pr_rs(PTRACE_SETREGSET, c, 0x40a, &en, 8, &ol);
    B40_CHK(r == 0, "enabled 0xf r=%ld; ", r);
    r = pr_rs(PTRACE_SETREGSET, c, 0x407, orig, 64, &ol);
    long r2 = pr_rs(PTRACE_SETREGSET, c, 0x408, og, 16, &ol);
    B40_CHK(r == 0 && r2 == 0, "restore r=%ld,%ld; ", r, r2);
    ptrace(PTRACE_CONT, c, 0, 0);
    waitpid(c, &st, 0);
    B40_CHK(WIFEXITED(st) && WEXITSTATUS(st) == 42, "child after own keys: status %#x; ", st);
    if (!WIFEXITED(st) && !WIFSIGNALED(st)) { kill(c, SIGKILL); waitpid(c, &st, 0); }
    report_case("pac_regsets", ok, det);
}

/* vmsplice() with one iovec longer than 1 MiB, as CRIU's parasite pushes a
 * memory area's pages into a page pipe (dump_pages(): up to 1,024 pages in one
 * iovec, SPLICE_F_GIFT | SPLICE_F_NONBLOCK). Linux fills the pipe from the
 * iovec until the pipe is full; b106 stopped each iovec at 1 MiB, so CRIU's
 * dump failed with "Can't splice all pages to pipe (1048576/883)". The other
 * way, vmsplice() from a pipe into one long iovec takes all that is buffered. */
static void case_vmsplice_large_iov(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    long pg = sysconf(_SC_PAGESIZE);
    const long np = 883;
    char *m = mmap(NULL, np * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { report_case("vmsplice_large_iov", 0, "mmap"); return; }
    for (long i = 0; i < np; i++) memset(m + i * pg, (int)((i * 13 + 1) & 0xff), pg);
    int p[2];
    if (pipe(p)) { report_case("vmsplice_large_iov", 0, "pipe"); munmap(m, np * pg); return; }
    long sz = fcntl(p[0], F_SETPIPE_SZ, 4L << 20);
    struct iovec iov = {m, np * pg};
    errno = 0;
    long r = vmsplice(p[1], &iov, 1, SPLICE_F_GIFT | SPLICE_F_NONBLOCK);
    B40_CHK(sz == (4L << 20) && r == np * pg, "to_pipe set=%ld r=%ld errno=%d; ", sz, r, errno);
    char fn[64];
    snprintf(fn, sizeof fn, "/tmp/vmsplice_large.%d", getpid());
    int fd = open(fn, O_RDWR | O_CREAT | O_TRUNC, 0600);
    long out = 0;
    while (fd >= 0 && r > 0 && out < r) {
        long k = splice(p[0], NULL, fd, NULL, r - out, SPLICE_F_MOVE | SPLICE_F_NONBLOCK);
        if (k <= 0) break;
        out += k;
    }
    int same = out == np * pg;
    char *b = malloc(pg);
    for (long i = 0; same && i < np; i++) {
        if (pread(fd, b, pg, i * pg) != pg || memcmp(b, m + i * pg, pg)) same = 0;
    }
    B40_CHK(same, "splice out=%ld contents differ; ", out);
    if (fd >= 0) { close(fd); unlink(fn); }
    close(p[0]);
    close(p[1]);
    /* a default 64 KiB pipe takes 16 pages and the call returns */
    if (pipe(p) == 0) {
        errno = 0;
        r = vmsplice(p[1], &iov, 1, SPLICE_F_GIFT | SPLICE_F_NONBLOCK);
        long dsz = fcntl(p[0], F_GETPIPE_SZ);
        B40_CHK(r == dsz, "small pipe r=%ld size=%ld errno=%d; ", r, dsz, errno);
        close(p[0]);
        close(p[1]);
    }
    /* from a pipe holding 600 pages into one 3 MiB iovec */
    if (pipe(p) == 0) {
        fcntl(p[0], F_SETPIPE_SZ, 4L << 20);
        long w = 0;
        while (w < 600 * pg) {
            long k = write(p[1], m + w, 600 * pg - w);
            if (k <= 0) break;
            w += k;
        }
        char *dst = mmap(NULL, 3L << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        struct iovec in = {dst, 3L << 20};
        errno = 0;
        r = vmsplice(p[0], &in, 1, SPLICE_F_NONBLOCK);
        B40_CHK(w == 600 * pg && r == 600 * pg && !memcmp(dst, m, 600 * pg), "to_user wrote=%ld r=%ld errno=%d; ", w, r, errno);
        errno = 0;
        r = vmsplice(p[0], &in, 1, SPLICE_F_NONBLOCK);
        B40_CHK(r == -1 && errno == EAGAIN, "empty to_user r=%ld errno=%d; ", r, errno);
        munmap(dst, 3L << 20);
        close(p[0]);
        close(p[1]);
    }
    free(b);
    munmap(m, np * pg);
    report_case("vmsplice_large_iov", ok, det);
}

/* PR_GET_TID_ADDRESS, which CRIU's parasite calls for every thread it dumps
 * (dump_thread_common(): "Unable to get the clear_child_tid address" on b107),
 * and PR_SET/GET_THP_DISABLE, whose value dump_misc() saves and restore sets.
 * Values and errors as stock 7.3 gives them (p92.c); fork keeps THP-disable. */
static int ptt_child(void *arg) {
    unsigned long v = 0;
    long r = prctl(40, &v, 0, 0, 0);
    return (r == 0 && v == (unsigned long)arg) ? 0 : 1;
}
static void case_prctl_tid_thp(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    static int tw;
    syscall(SYS_set_tid_address, &tw);
    unsigned long v = 0;
    errno = 0;
    long r = prctl(40, &v, 1, 1, 1);
    B40_CHK(r == 0 && v == (unsigned long)&tw, "tid r=%ld errno=%d match=%d; ", r, errno, v == (unsigned long)&tw);
    errno = 0;
    r = prctl(40, (void *)8, 0, 0, 0);
    B40_CHK(r == -1 && errno == EFAULT, "tid bad ptr r=%ld errno=%d; ", r, errno);
    static char stk[65536];
    static int ctid;
    pid_t cc = clone(ptt_child, stk + sizeof stk, CLONE_CHILD_CLEARTID | SIGCHLD, &ctid, NULL, NULL, &ctid);
    int st = -1;
    if (cc > 0) waitpid(cc, &st, 0);
    B40_CHK(cc > 0 && WIFEXITED(st) && WEXITSTATUS(st) == 0, "cleartid child status=%#x; ", st);
    errno = 0;
    long g = prctl(42, 0, 0, 0, 0);
    B40_CHK(g == 0, "thp get0=%ld errno=%d; ", g, errno);
    long s = prctl(41, 1, 0, 0, 0);
    g = prctl(42, 0, 0, 0, 0);
    B40_CHK(s == 0 && g == 1, "thp set1=%ld get=%ld; ", s, g);
    s = prctl(41, 1, 2, 0, 0);
    g = prctl(42, 0, 0, 0, 0);
    B40_CHK(s == 0 && g == 3, "thp except_advised=%ld get=%ld; ", s, g);
    errno = 0; s = prctl(41, 1, 4, 0, 0);
    B40_CHK(s == -1 && errno == EINVAL, "thp flag4=%ld; ", s);
    errno = 0; s = prctl(41, 0, 2, 0, 0);
    B40_CHK(s == -1 && errno == EINVAL, "thp clear_with_flag=%ld; ", s);
    errno = 0; s = prctl(41, 1, 0, 1, 0);
    B40_CHK(s == -1 && errno == EINVAL, "thp arg4=%ld; ", s);
    s = prctl(41, 2, 0, 0, 0);
    g = prctl(42, 0, 0, 0, 0);
    B40_CHK(s == 0 && g == 1, "thp set2=%ld get=%ld; ", s, g);
    errno = 0; g = prctl(42, 1, 0, 0, 0);
    B40_CHK(g == -1 && errno == EINVAL, "thp get_arg=%ld; ", g);
    pid_t c = fork();
    if (c == 0) _exit(prctl(42, 0, 0, 0, 0) == 1 ? 0 : 1);
    st = -1;
    waitpid(c, &st, 0);
    B40_CHK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "thp fork child status=%#x; ", st);
    s = prctl(41, 0, 0, 0, 0);
    g = prctl(42, 0, 0, 0, 0);
    B40_CHK(s == 0 && g == 0, "thp clear=%ld get=%ld; ", s, g);
    report_case("prctl_tid_thp", ok, det);
}

/* CRIU's fdstore (criu/fdstore.c): an AF_UNIX datagram socket bound to an
 * abstract name and connected to itself queues each fd as a 1-byte message
 * with SCM_RIGHTS; fd n comes back with SO_PEEK_OFF = n and MSG_PEEK. A
 * peek clones the message's fds (unix_peek_fds()) and moves the offset on by
 * the bytes read; a plain read takes the message's length off it; a peek
 * past the queue is EAGAIN. On b108 a peek returned no fds and left the
 * offset alone, and restore stopped: "Unable to get a file descriptor with
 * the 1 id". */
static int udpf_send(int sk, int fd) {
    char c = 'x';
    struct iovec iov = {&c, 1};
    char cb[CMSG_SPACE(sizeof(int))];
    struct msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_iov = &iov; m.msg_iovlen = 1; m.msg_control = cb; m.msg_controllen = sizeof cb;
    struct cmsghdr *h = CMSG_FIRSTHDR(&m);
    h->cmsg_level = SOL_SOCKET; h->cmsg_type = SCM_RIGHTS; h->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(h), &fd, sizeof fd);
    return (int)sendmsg(sk, &m, 0);
}
static int udpf_recv(int sk, int flags, int *fd_out) {
    char c = 0;
    struct iovec iov = {&c, 1};
    char cb[CMSG_SPACE(sizeof(int))];
    struct msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_iov = &iov; m.msg_iovlen = 1; m.msg_control = cb; m.msg_controllen = sizeof cb;
    *fd_out = -1;
    int r = (int)recvmsg(sk, &m, flags | MSG_DONTWAIT);
    if (r < 0) return -errno;
    struct cmsghdr *h = CMSG_FIRSTHDR(&m);
    if (h && h->cmsg_level == SOL_SOCKET && h->cmsg_type == SCM_RIGHTS) memcpy(fd_out, CMSG_DATA(h), sizeof(int));
    return r;
}
static int udpf_off(int sk) {
    int po = -99;
    socklen_t pl = sizeof po;
    getsockopt(sk, SOL_SOCKET, SO_PEEK_OFF, &po, &pl);
    return po;
}
static void case_unix_dgram_peek_fds(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    int sk = socket(AF_UNIX, SOCK_DGRAM, 0);
    struct sockaddr_un ad;
    memset(&ad, 0, sizeof ad);
    ad.sun_family = AF_UNIX;
    int al = snprintf(ad.sun_path, sizeof ad.sun_path, "X/rm-fdstore-%d", getpid()) + (int)sizeof(ad.sun_family);
    ad.sun_path[0] = 0;
    int bi = bind(sk, (struct sockaddr *)&ad, al);
    int co = connect(sk, (struct sockaddr *)&ad, al);
    B40_CHK(sk >= 0 && bi == 0 && co == 0, "setup sk=%d bind=%d connect=%d errno=%d; ", sk, bi, co, errno);
    const char *paths[3] = {"/proc/self/stat", "/dev/null", "/proc/self/status"};
    ino_t ino[3];
    int orig1 = -1;
    for (int i = 0; i < 3; i++) {
        int f = open(paths[i], O_RDONLY);
        struct stat st;
        fstat(f, &st);
        ino[i] = st.st_ino;
        int s = udpf_send(sk, f);
        B40_CHK(s == 1, "send %d r=%d errno=%d; ", i, s, errno);
        if (i == 1) orig1 = f; else close(f);
    }
    int order[5] = {0, 1, 2, 0, 1};
    for (int k = 0; k < 5; k++) {
        int id = order[k], fd = -1;
        setsockopt(sk, SOL_SOCKET, SO_PEEK_OFF, &id, sizeof id);
        int r = udpf_recv(sk, MSG_PEEK, &fd);
        int match = 0;
        if (fd >= 0) {
            struct stat st;
            fstat(fd, &st);
            match = st.st_ino == ino[id];
            if (id == 1) {
                /* the same open file description: an offset set on one shows on the other */
                lseek(orig1, 0, SEEK_SET);
                match = match && fcntl(fd, F_GETFL) == fcntl(orig1, F_GETFL);
            }
            close(fd);
        }
        int po = udpf_off(sk);
        B40_CHK(r == 1 && match && po == id + 1, "peek id=%d r=%d fd=%d match=%d off_after=%d; ", id, r, fd, match, po);
    }
    int fd = -1;
    int r = udpf_recv(sk, 0, &fd);
    int po = udpf_off(sk);
    struct stat st;
    int m0 = fd >= 0 && fstat(fd, &st) == 0 && st.st_ino == ino[0];
    B40_CHK(r == 1 && m0 && po == 1, "read r=%d match=%d off_after=%d; ", r, m0, po);
    if (fd >= 0) close(fd);
    int ten = 10;
    setsockopt(sk, SOL_SOCKET, SO_PEEK_OFF, &ten, sizeof ten);
    r = udpf_recv(sk, MSG_PEEK, &fd);
    B40_CHK(r == -EAGAIN, "peek past queue r=%d; ", r);
    if (orig1 >= 0) close(orig1);
    close(sk);
    report_case("unix_dgram_peek_fds", ok, det);
}

/* A tracer that is not the parent kills its interrupted tracee and at once
 * waits with wait4(-1, __WALL), as CRIU's pstree_wait() does after a dump.
 * Linux keeps the dying tracee on the tracer's list until the tracer reaps it,
 * so the wait returns it (killed by SIGKILL) and the next is ECHILD. On b109
 * about a quarter of such waits returned ECHILD (p95.c: 78 and 84 of 300),
 * and CRIU's dump hit BUG() in pstree_wait(). */
static int pkw_one(int spin) {
    pid_t v = fork();
    if (v == 0) {
        if (spin) { volatile unsigned long k = 0; for (;;) k++; }
        for (;;) pause();
    }
    pid_t t = fork();
    if (t == 0) {
        int st;
        if (ptrace(PTRACE_SEIZE, v, 0, 0)) _exit(10);
        if (ptrace(PTRACE_INTERRUPT, v, 0, 0)) _exit(11);
        if (waitpid(v, &st, __WALL) != v || !WIFSTOPPED(st)) _exit(12);
        kill(v, SIGKILL);
        pid_t w = wait4(-1, &st, __WALL, NULL);
        if (w < 0) _exit(errno == ECHILD ? 20 : 21);
        if (w != v) _exit(22);
        if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGKILL) _exit(23);
        if (wait4(-1, &st, __WALL, NULL) > 0) _exit(24);
        _exit(0);
    }
    int st = 0, vst = 0;
    waitpid(t, &st, 0);
    pid_t r = waitpid(v, &vst, 0);
    int rc = WIFEXITED(st) ? WEXITSTATUS(st) : 100 + WTERMSIG(st);
    if (rc == 0 && !(r == v && WIFSIGNALED(vst) && WTERMSIG(vst) == SIGKILL)) rc = 30;
    return rc;
}
static void case_ptrace_kill_wait(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    for (int spin = 0; spin < 2; spin++) {
        int bad = 0, first = 0;
        for (int i = 0; i < 150; i++) {
            int rc = pkw_one(spin);
            if (rc) { if (!bad) first = rc; bad++; }
        }
        B40_CHK(bad == 0, "%s: %d/150 failed (first rc %d); ", spin ? "spin" : "pause", bad, first);
    }
    report_case("ptrace_kill_wait", ok, det);
}

/* A tracer that is not the parent traces only the leader of a two-thread
 * process, and the other thread execs. de_thread() releases the old leader
 * silently (release_task() -> ptrace_unlink(): a wake-up and no status), so
 * the tracer, with nothing else to wait for, gets ECHILD. On b110 the leader
 * left a note for its exit report on the tracer that only the zombie stage
 * removed; exec never gets there, so the tracer's wait blocked for good. */
static int pel_go_fd = -1;
static void *pel_thread(void *a) {
    char c;
    (void)a;
    if (read(pel_go_fd, &c, 1) != 1) _exit(50);
    char *av[] = {"test_remediation", "--pause-exec-child", NULL};
    execv("/proc/self/exe", av);
    _exit(51);
}
static void case_ptrace_exec_leader_wait(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    int go[2];
    if (pipe(go)) { report_case("ptrace_exec_leader_wait", 0, "pipe failed"); return; }
    pid_t p = fork();
    if (p == 0) {
        close(go[1]);
        pel_go_fd = go[0];
        pthread_t th;
        if (pthread_create(&th, NULL, pel_thread, NULL)) _exit(52);
        for (;;) pause();
    }
    close(go[0]);
    pid_t t = fork();
    if (t == 0) {
        if (ptrace(PTRACE_SEIZE, p, 0, 0)) _exit(10);
        if (write(go[1], "x", 1) != 1) _exit(11);
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        int events = 0;
        for (;;) {
            int st;
            pid_t w = wait4(-1, &st, __WALL | WNOHANG, NULL);
            if (w < 0) _exit(errno == ECHILD ? (events > 9 ? 9 : events) : 21);
            if (w > 0) events++;
            clock_gettime(CLOCK_MONOTONIC, &t1);
            if (t1.tv_sec - t0.tv_sec > 5) _exit(30);
            usleep(1000);
        }
    }
    close(go[1]);
    int st = 0;
    waitpid(t, &st, 0);
    int rc = WIFEXITED(st) ? WEXITSTATUS(st) : 100 + WTERMSIG(st);
    B40_CHK(rc < 10, "tracer wait4(-1, __WALL) after the exec: rc %d (30 = still waiting after 5 s, 1-9 = statuses before ECHILD); ", rc);
    char path[64], cmd[256] = "";
    snprintf(path, sizeof path, "/proc/%d/cmdline", (int)p);
    int fd = open(path, O_RDONLY);
    ssize_t n = fd >= 0 ? read(fd, cmd, sizeof cmd - 1) : -1;
    if (fd >= 0) close(fd);
    int execd = 0;
    for (ssize_t i = 0; i + 1 < n; i++)
        if (cmd[i] == 0 && strcmp(cmd + i + 1, "--pause-exec-child") == 0) execd = 1;
    B40_CHK(execd, "the thread's exec did not complete (cmdline %zd bytes); ", n);
    kill(p, SIGKILL);
    waitpid(p, NULL, 0);
    report_case("ptrace_exec_leader_wait", ok, det);
}

/* The CPU-time clocks never go back. Linux's task_sched_runtime() reads a
 * task's runtime under its run queue's lock. b111 read runtime_ns and the
 * CPU's last switch time apart: a tick between the two reads moved its slice
 * into runtime_ns after the first one, and the clock fell by one tick
 * (inconsistency-check: CLOCK_PROCESS_CPUTIME_ID back 3,995,376 ns). */
static volatile int cpm_stop;
static void *cpm_spin(void *a) { (void)a; while (!cpm_stop) { } return NULL; }
static long cpm_back(clockid_t id, double secs, long long *worst, long *reads) {
    struct timespec a, b, t0, t;
    long back = 0, n = 0;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    clock_gettime(id, &a);
    for (;;) {
        clock_gettime(id, &b);
        long long d = (long long)(b.tv_sec - a.tv_sec) * 1000000000LL + (b.tv_nsec - a.tv_nsec);
        if (d < 0) { back++; if (-d > *worst) *worst = -d; }
        a = b;
        if ((++n & 1023) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t);
            if ((t.tv_sec - t0.tv_sec) + (t.tv_nsec - t0.tv_nsec) / 1e9 > secs) break;
        }
    }
    *reads = n;
    return back;
}
static void case_cputime_monotonic(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    long long w1 = 0, w2 = 0, w3 = 0;
    long n1 = 0, n2 = 0, n3 = 0;
    long b1 = cpm_back(CLOCK_PROCESS_CPUTIME_ID, 1.2, &w1, &n1);
    long b2 = cpm_back(CLOCK_THREAD_CPUTIME_ID, 1.2, &w2, &n2);
    pthread_t th;
    cpm_stop = 0;
    int pe = pthread_create(&th, NULL, cpm_spin, NULL);
    long b3 = pe == 0 ? cpm_back(CLOCK_PROCESS_CPUTIME_ID, 1.2, &w3, &n3) : -1;
    cpm_stop = 1;
    if (pe == 0) pthread_join(th, NULL);
    B40_CHK(b1 == 0, "process clock back %ld of %ld reads (worst %lld ns); ", b1, n1, w1);
    B40_CHK(b2 == 0, "thread clock back %ld of %ld reads (worst %lld ns); ", b2, n2, w2);
    B40_CHK(b3 == 0, "process clock with a spinning thread back %ld of %ld reads (worst %lld ns); ", b3, n3, w3);
    report_case("cputime_monotonic", ok, det);
}

/* CLOCK_PROCESS_CPUTIME_ID does not go back as threads exit: Linux moves an
 * exiting thread's runtime into the group's sum as it unhashes the thread,
 * under sig->stats_lock (__exit_signal()). b112 took the thread off the list
 * early in exit and added its runtime at the end, so meanwhile the clock
 * lacked it (p97: back 191 times in 4 s, by up to 50 ms). */
static volatile int cte_stop;
static void *cte_burn(void *a) {
    long ms = (long)a;
    struct timespec t0, t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t0);
    do { clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); }
    while ((t.tv_sec - t0.tv_sec) * 1000 + (t.tv_nsec - t0.tv_nsec) / 1000000 < ms);
    return NULL;
}
static void *cte_spawner(void *a) {
    long *exited = a;
    unsigned s = 1;
    while (!cte_stop) {
        pthread_t th[2];
        int made[2];
        for (int i = 0; i < 2; i++) {
            s = s * 1103515245 + 12345;
            made[i] = pthread_create(&th[i], NULL, cte_burn, (void *)(long)(10 + (s >> 16) % 41)) == 0;
        }
        for (int i = 0; i < 2; i++) if (made[i]) { pthread_join(th[i], NULL); (*exited)++; }
    }
    return NULL;
}
static void case_cputime_thread_exit(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    long exited = 0, back = 0, n = 0;
    long long worst = 0;
    pthread_t sp;
    cte_stop = 0;
    int pe = pthread_create(&sp, NULL, cte_spawner, &exited);
    struct timespec a, b, t0, t;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &a);
    for (;;) {
        clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &b);
        long long d = (long long)(b.tv_sec - a.tv_sec) * 1000000000LL + (b.tv_nsec - a.tv_nsec);
        if (d < 0) { back++; if (-d > worst) worst = -d; }
        a = b;
        if ((++n & 1023) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t);
            if ((t.tv_sec - t0.tv_sec) + (t.tv_nsec - t0.tv_nsec) / 1e9 > 2.0) break;
        }
    }
    cte_stop = 1;
    if (pe == 0) pthread_join(sp, NULL);
    B40_CHK(pe == 0, "pthread_create %d; ", pe);
    B40_CHK(exited >= 20, "only %ld threads exited; ", exited);
    B40_CHK(back == 0, "process clock back %ld of %ld reads (worst %lld ns) as %ld threads exited; ", back, n, worst, exited);
    report_case("cputime_thread_exit", ok, det);
}

/* RLIMIT_CPU counts the whole process: Linux's group CPU timer sums every
 * thread (posix-cpu-timers.c). b113's tick compared the limit with the threads
 * gone plus the running one, so four busy threads ran about four times the
 * soft limit before SIGXCPU. */
static volatile int rlc_stop;
static volatile long long rlc_at_ns;
static void rlc_xcpu(int s) {
    (void)s;
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    if (!rlc_at_ns) rlc_at_ns = t.tv_sec * 1000000000LL + t.tv_nsec;
    rlc_stop = 1;
}
static void *rlc_spin(void *a) {
    (void)a;
    struct timespec t0, t;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    do { for (volatile int i = 0; i < 20000; i++) ; clock_gettime(CLOCK_MONOTONIC, &t); }
    while (!rlc_stop && t.tv_sec - t0.tv_sec < 6);
    return NULL;
}
static void case_rlimit_cpu_threads(void) {
    char det[256] = "";
    int dl = 0, ok = 1, fds[2], st = 0;
    if (pipe(fds)) { report_case("rlimit_cpu_threads", 0, "pipe"); return; }
    pid_t c = fork();
    if (c == 0) {
        struct rlimit rl = {1, 20};
        pthread_t th[3];
        signal(SIGXCPU, rlc_xcpu);
        if (setrlimit(RLIMIT_CPU, &rl)) _exit(2);
        for (int i = 0; i < 3; i++) if (pthread_create(&th[i], NULL, rlc_spin, NULL)) _exit(3);
        rlc_spin(NULL);
        for (int i = 0; i < 3; i++) pthread_join(th[i], NULL);
        long long v = rlc_at_ns;
        _exit(write(fds[1], &v, sizeof v) == sizeof v ? 0 : 4);
    }
    close(fds[1]);
    long long v = -1;
    if (read(fds[0], &v, sizeof v) != sizeof v) v = -1;
    close(fds[0]);
    waitpid(c, &st, 0);
    B40_CHK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "child status 0x%x; ", st);
    B40_CHK(v >= 990000000LL && v <= 1300000000LL, "SIGXCPU at %lld ms of process CPU time, limit 1000; ", v / 1000000);
    report_case("rlimit_cpu_threads", ok, det);
}

/* A process CPU timer's signal goes to the thread that uses the time, never to
 * an idle one (posixtimer_get_target(); kselftest posix_timers "check signal
 * distribution"). b118's timer fired on the CPU it was armed on: once the busy
 * thread had moved, the signal woke the sleeping main thread. `what`: a
 * CLOCK_PROCESS_CPUTIME_ID timer, a CLOCK_THREAD_CPUTIME_ID one, ITIMER_PROF. */
static volatile int cts_n, cts_idle, cts_what;
static pthread_t cts_busy;
static void cts_sig(int s) {
    (void)s;
    if (!pthread_equal(pthread_self(), cts_busy)) cts_idle++;
    cts_n++;
}
static void cts_pin(int cpu) {
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(cpu, &cs);
    sched_setaffinity(0, sizeof cs, &cs);
}
static void *cts_run(void *a) {
    (void)a;
    cts_busy = pthread_self();
    usleep(20000); /* main is in pthread_join() */
    for (int i = 0; i < 40; i++) {
        timer_t id;
        struct sigevent ev;
        memset(&ev, 0, sizeof ev);
        ev.sigev_notify = SIGEV_SIGNAL;
        ev.sigev_signo = SIGPROF;
        struct itimerspec it = {{0, 0}, {0, 5000000}};
        struct itimerval iv = {{0, 0}, {0, 5000}};
        int before = cts_n;
        cts_pin(i & 1);
        if (cts_what == 2) setitimer(ITIMER_PROF, &iv, NULL);
        else {
            if (timer_create(cts_what ? CLOCK_THREAD_CPUTIME_ID : CLOCK_PROCESS_CPUTIME_ID, &ev, &id)) return (void *)1;
            timer_settime(id, 0, &it, NULL);
        }
        cts_pin(!(i & 1));
        struct timespec t0, t;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        do clock_gettime(CLOCK_MONOTONIC, &t);
        while (cts_n == before && t.tv_sec - t0.tv_sec < 3);
        if (cts_what != 2) timer_delete(id);
        if (cts_n == before) return (void *)2;
    }
    return NULL;
}
static void case_cpu_timer_target(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    static const char *const name[] = { "process clock", "thread clock", "ITIMER_PROF" };
    struct sigaction sa, old;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = cts_sig;
    sa.sa_flags = SA_RESTART;
    sigaction(SIGPROF, &sa, &old);
    for (int w = 0; w < 3; w++) {
        pthread_t th;
        void *r = NULL;
        cts_what = w; cts_n = cts_idle = 0;
        if (pthread_create(&th, NULL, cts_run, NULL)) { B40_CHK(0, "pthread_create; "); break; }
        pthread_join(th, &r);
        B40_CHK(r == NULL, "%s: thread returned %ld after %d signals; ", name[w], (long)r, cts_n);
        B40_CHK(cts_idle == 0, "%s: %d of %d signals ran in the idle thread; ", name[w], cts_idle, cts_n);
    }
    sigaction(SIGPROF, &old, NULL);
    report_case("cpu_timer_target", ok, det);
}

/* ITIMER_VIRTUAL and ITIMER_PROF count the process's CPU time, all threads
 * (set_cpu_itimer()). b118 counted wall time: a sleeping process got SIGPROF. */
static volatile int itc_hits;
static volatile long long itc_cpu;
static void itc_sig(int s) {
    (void)s;
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    if (!itc_hits++) itc_cpu = t.tv_sec * 1000000000LL + t.tv_nsec;
    rlc_stop = 1;
}
static void case_itimer_cpu_time(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    static const int which[2] = { ITIMER_VIRTUAL, ITIMER_PROF }, sig[2] = { SIGVTALRM, SIGPROF };
    for (int w = 0; w < 2; w++) {
        struct sigaction sa, old;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = itc_sig;
        sigaction(sig[w], &sa, &old);
        itc_hits = 0; itc_cpu = 0; rlc_stop = 0;
        struct timespec t;
        clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
        long long c0 = t.tv_sec * 1000000000LL + t.tv_nsec;
        struct itimerval iv = {{0, 0}, {0, 200000}}, off = {{0, 0}, {0, 0}}, cur;
        setitimer(which[w], &iv, NULL);
        struct timespec ts = {0, 500000000};
        nanosleep(&ts, NULL);
        getitimer(which[w], &cur);
        B40_CHK(itc_hits == 0, "timer %d fired in a sleeping process; ", which[w]);
        B40_CHK(cur.it_value.tv_sec == 0 && cur.it_value.tv_usec > 150000, "timer %d has %ld us left after a sleep; ", which[w], (long)cur.it_value.tv_usec);
        pthread_t th[3];
        for (int i = 0; i < 3; i++) pthread_create(&th[i], NULL, rlc_spin, NULL);
        rlc_spin(NULL);
        for (int i = 0; i < 3; i++) pthread_join(th[i], NULL);
        setitimer(which[w], &off, NULL);
        long long used = itc_cpu - c0;
        /* user time leaves out system time, so it_virtual may be later */
        B40_CHK(itc_hits == 1 && used >= 195000000LL && used <= 320000000LL, "timer %d: %d signals, at %lld ms of CPU time, want 200; ", which[w], itc_hits, used / 1000000);
        sigaction(sig[w], &old, NULL);
    }
    report_case("itimer_cpu_time", ok, det);
}

/* /proc/<pid>/syscall shows all six arguments of the call a thread sleeps in,
 * and those of a read of one's own file. b120 printed 0x0 for the third to
 * the sixth. */
static void case_proc_syscall_args(void) {
    char det[420] = "", b[256] = "", want[128], p[64];
    int dl = 0, ok = 1, st;
    static int word = 7;
    pid_t c = fork();
    if (c == 0) {
        syscall(SYS_futex, &word, 9 /* WAIT_BITSET */ | 128, 7, NULL, 0x1234, 0x5a5a);
        _exit(0);
    }
    usleep(200000);
    snprintf(p, sizeof p, "/proc/%d/syscall", (int)c);
    int fd = open(p, O_RDONLY);
    ssize_t n = read(fd, b, sizeof b - 1);
    b[n > 0 ? n : 0] = 0;
    close(fd);
    snprintf(want, sizeof want, "98 0x%lx 0x89 0x7 0x0 0x1234 0x5a5a 0x", (unsigned long)&word);
    B40_CHK(!strncmp(b, want, strlen(want)), "asleep: %.120s, want %s; ", b, want);
    kill(c, SIGKILL);
    waitpid(c, &st, 0);
    fd = open("/proc/self/syscall", O_RDONLY);
    memset(b, 0, sizeof b);
    n = read(fd, b, 200);
    snprintf(want, sizeof want, "63 0x%x 0x%lx 0xc8 0x", fd, (unsigned long)b);
    B40_CHK(!strncmp(b, want, strlen(want)), "self: %.120s, want %s; ", b, want);
    close(fd);
    report_case("proc_syscall_args", ok, det);
}

/* Batch 57: programs the checker must refuse. b113 loaded every one of them,
 * and the JIT then ran their loads and stores unchecked. `want` is stock
 * 7.3's errno; 0 marks a control that must load, -1 a refusal whose errno
 * differs (pointer math with an unbounded scalar: EINVAL on Linux, EACCES
 * here). */
static long bc_bpf(int cmd, union bpf_attr *a) { return syscall(__NR_bpf, cmd, a, sizeof(*a)); }
/* When set, the program's second function begins here and both get BTF
 * func_info, which Linux wants of a program with a callback. */
static int bc_cb_insn;
static int bc_btf(void) {
    static const struct {
        struct { uint16_t magic; uint8_t version, flags; uint32_t hdr_len, type_off, type_len, str_off, str_len; } h;
        uint32_t t[4 + 3 + 3 + 3];
        char s[16];
    } b = {
        { 0xeb9f, 1, 0, 24, 0, 52, 52, 13 },
        { 1, 1u << 24, 4, 1u << 24 | 32,   /* [1] int, signed, 32 bits */
          0, 13u << 24, 1,                 /* [2] int (void) */
          5, 12u << 24, 2,                 /* [3] main */
          10, 12u << 24, 2 },              /* [4] cb */
        "\0int\0main\0cb",
    };
    union bpf_attr a;
    memset(&a, 0, sizeof(a));
    a.btf = (uint64_t)(uintptr_t)&b;
    a.btf_size = 24 + 52 + 13;
    return (int)bc_bpf(BPF_BTF_LOAD, &a);
}
static int bc_load(int type, const struct bpf_insn *p, int n) {
    static char lic[] = "GPL";
    struct bpf_func_info fi[2] = { { 0, 3 }, { bc_cb_insn, 4 } };
    int btf = -1;
    union bpf_attr a;
    memset(&a, 0, sizeof(a));
    if (bc_cb_insn) {
        if ((btf = bc_btf()) < 0) return -1000 - errno;
        a.prog_btf_fd = btf;
        a.func_info_rec_size = sizeof(fi[0]);
        a.func_info = (uint64_t)(uintptr_t)fi;
        a.func_info_cnt = 2;
    }
    a.prog_type = type;
    a.insn_cnt = n;
    a.insns = (uint64_t)(uintptr_t)p;
    a.license = (uint64_t)(uintptr_t)lic;
    int fd = (int)bc_bpf(BPF_PROG_LOAD, &a);
    int e = errno;
    if (btf >= 0) close(btf);
    return fd >= 0 ? fd : -e;
}
static int bc_map(int type) {
    union bpf_attr a;
    memset(&a, 0, sizeof(a));
    a.map_type = type;
    a.key_size = 4;
    a.value_size = 8;
    a.max_entries = 4;
    return (int)bc_bpf(BPF_MAP_CREATE, &a);
}
#define BC_EXIT INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0)
#define BC_MOVK(d, i) INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, d, 0, 0, i)
#define BC_MOVX(d, s) INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, d, s, 0, 0)
#define BC_LOOKUP(m) \
    INSN_RAW(BPF_ST | BPF_MEM | BPF_W, 10, 0, -4, 0), \
    INSN_RAW(BPF_LD | BPF_DW | BPF_IMM, 1, BPF_PSEUDO_MAP_FD, 0, m), INSN_RAW(0, 0, 0, 0, 0), \
    BC_MOVX(2, 10), INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 2, 0, 0, -4), \
    INSN_RAW(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_map_lookup_elem)
static void bc_want(const char *name, int type, const struct bpf_insn *p, int n, int want,
                    int *ok, char *det, size_t dsz, int *dl) {
    int r = bc_load(type, p, n);
    int got = r >= 0 ? 0 : -r;
    if (r >= 0) close(r);
    if (want < 0 ? !got : got != want) {
        *ok = 0;
        *dl += snprintf(det + *dl, *dl < (int)dsz ? dsz - *dl : 0, "%s: errno %d, want %d; ", name, got, want);
        if (*dl >= (int)dsz) *dl = dsz - 1;
    }
}
#define BC_WANT(name, type, p, want) bc_want(name, type, p, sizeof(p) / sizeof((p)[0]), want, &ok, det, sizeof(det), &dl)
static void case_ebpf_checker_refusals(void) {
    char det[900] = "";
    int dl = 0, ok = 1;
    /* a hash: Linux needs no null check of an array lookup whose constant key
     * is in range */
    int m = bc_map(BPF_MAP_TYPE_HASH);
    if (m < 0) { report_case("ebpf_checker_refusals", 0, "map"); return; }
    struct bpf_insn r0_callee[] = {
        INSN_RAW(BPF_ST | BPF_MEM | BPF_DW, 10, 0, -8, 0), BC_MOVX(0, 10),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 0, 0, 0, -8),
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 2), BC_MOVK(0, 0), BC_EXIT,
        INSN_RAW(BPF_ST | BPF_MEM | BPF_DW, 0, 0, 0, 1), BC_MOVK(0, 0), BC_EXIT,
    };
    BC_WANT("r0_in_callee", BPF_PROG_TYPE_SOCKET_FILTER, r0_callee, EACCES);
#define BC_TWO_LOOKUPS(rd) { \
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 7), BC_MOVX(6, 0), \
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 5), \
        INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 2, 0), \
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 0, rd, 0, 0), BC_EXIT, BC_MOVK(0, 0), BC_EXIT, \
        BC_LOOKUP(m), BC_EXIT }
    struct bpf_insn two_ok[] = BC_TWO_LOOKUPS(0), two_bad[] = BC_TWO_LOOKUPS(6);
    BC_WANT("second_lookup_checked", BPF_PROG_TYPE_SOCKET_FILTER, two_ok, 0);
    BC_WANT("first_lookup_unchecked", BPF_PROG_TYPE_SOCKET_FILTER, two_bad, EACCES);
#define BC_NULL_CHECK(cls) { \
        BC_LOOKUP(m), INSN_RAW(cls | BPF_JNE | BPF_K, 0, 0, 2, 0), BC_MOVK(0, 0), BC_EXIT, \
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 0, 0, 0, 0), BC_EXIT }
    struct bpf_insn nc64[] = BC_NULL_CHECK(BPF_JMP), nc32[] = BC_NULL_CHECK(BPF_JMP32);
    BC_WANT("null_check", BPF_PROG_TYPE_SOCKET_FILTER, nc64, 0);
    BC_WANT("null_check_jmp32", BPF_PROG_TYPE_SOCKET_FILTER, nc32, EACCES);
#define BC_PKT(cls) { \
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, 2, 1, offsetof(struct __sk_buff, data), 0), \
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, 3, 1, offsetof(struct __sk_buff, data_end), 0), \
        BC_MOVX(4, 2), INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 4, 0, 0, 4), BC_MOVK(0, 0), \
        INSN_RAW(cls | BPF_JGT | BPF_X, 4, 3, 1, 0), INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, 0, 2, 0, 0), BC_EXIT }
    struct bpf_insn pk64[] = BC_PKT(BPF_JMP), pk32[] = BC_PKT(BPF_JMP32);
    BC_WANT("packet_end", BPF_PROG_TYPE_SCHED_CLS, pk64, 0);
    BC_WANT("packet_end_jmp32", BPF_PROG_TYPE_SCHED_CLS, pk32, EACCES);
#define BC_FOR_EACH(op, src, ret) { \
        BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 10, 0), BC_MOVX(6, 0), \
        INSN_RAW(BPF_LD | BPF_DW | BPF_IMM, 1, BPF_PSEUDO_MAP_FD, 0, m), INSN_RAW(0, 0, 0, 0, 0), \
        INSN_RAW(BPF_LD | BPF_DW | BPF_IMM, 2, BPF_PSEUDO_FUNC, 0, 8), INSN_RAW(0, 0, 0, 0, 0), \
        BC_MOVK(3, 0), BC_MOVK(4, 0), INSN_RAW(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_for_each_map_elem), \
        INSN_RAW(BPF_ALU64 | BPF_ADD | op, 6, src, 0, 0), INSN_RAW(BPF_ST | BPF_MEM | BPF_B, 6, 0, 0, 0), \
        BC_MOVK(0, 0), BC_EXIT, BC_MOVK(0, ret), BC_EXIT }
    struct bpf_insn fe_ok[] = BC_FOR_EACH(BPF_K, 0, 0), fe_r0[] = BC_FOR_EACH(BPF_X, 0, 0), fe_ret[] = BC_FOR_EACH(BPF_K, 0, 2);
    bc_cb_insn = 19;
    BC_WANT("for_each", BPF_PROG_TYPE_SOCKET_FILTER, fe_ok, 0);
    BC_WANT("for_each_count_as_offset", BPF_PROG_TYPE_SOCKET_FILTER, fe_r0, -1);
    BC_WANT("for_each_callback_returns_2", BPF_PROG_TYPE_SOCKET_FILTER, fe_ret, EINVAL);
    bc_cb_insn = 0;
    struct bpf_insn into_main[] = {
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 2), BC_MOVK(0, 0), BC_EXIT,
        BC_MOVK(0, 0), INSN_RAW(BPF_JMP | BPF_JA, 0, 0, -3, 0),
    };
    BC_WANT("jump_out_of_function", BPF_PROG_TYPE_SOCKET_FILTER, into_main, EINVAL);
    struct bpf_insn falls_in[] = {
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 1), BC_MOVK(0, 0), BC_MOVK(0, 0), BC_EXIT,
    };
    BC_WANT("fall_into_function", BPF_PROG_TYPE_SOCKET_FILTER, falls_in, EINVAL);
    struct bpf_insn swap[] = {
        BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 5, 0), BC_MOVK(3, 0x100),
        INSN_RAW(BPF_ALU64 | BPF_END, 3, 0, 0, 64), INSN_RAW(BPF_ALU64 | BPF_SUB | BPF_K, 3, 0, 0, 0x100),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_X, 0, 3, 0, 0), INSN_RAW(BPF_ST | BPF_MEM | BPF_B, 0, 0, 0, 0),
        BC_MOVK(0, 0), BC_EXIT,
    };
    BC_WANT("bswap_as_offset", BPF_PROG_TYPE_SOCKET_FILTER, swap, -1);
    close(m);
    report_case("ebpf_checker_refusals", ok, dl ? det : "9 refused, 4 controls load");
}

/* What accepted programs return: bswap, sign-extending moves (also after a
 * map access) and a loop back to a function's first instruction, which must
 * not run the function's prologue again. */
static long bc_run(const struct bpf_insn *p, int n) {
    int fd = bc_load(BPF_PROG_TYPE_SOCKET_FILTER, p, n);
    if (fd < 0) return fd;
    unsigned char pkt[64] = {0};
    union bpf_attr a;
    memset(&a, 0, sizeof(a));
    a.test.prog_fd = fd;
    a.test.data_in = (uint64_t)(uintptr_t)pkt;
    a.test.data_size_in = sizeof(pkt);
    a.test.repeat = 1;
    long r = bc_bpf(BPF_PROG_TEST_RUN, &a) ? -(long)errno : (long)a.test.retval;
    close(fd);
    return r;
}
#define BC_RUN(name, p, want) do { long r_ = bc_run(p, sizeof(p) / sizeof((p)[0])); \
    B40_CHK(r_ == (long)(want), "%s: %ld, want %ld; ", name, r_, (long)(want)); } while (0)
static void case_ebpf_program_results(void) {
    char det[600] = "";
    int dl = 0, ok = 1;
    int m = bc_map(BPF_MAP_TYPE_ARRAY);
    if (m < 0) { report_case("ebpf_program_results", 0, "map"); return; }
#define BC_SWAP(cls, bits, shr) { BC_MOVK(0, 0x11223344), INSN_RAW(cls | BPF_END, 0, 0, 0, bits), \
        INSN_RAW(BPF_ALU64 | BPF_RSH | BPF_K, 0, 0, 0, shr), BC_EXIT }
    struct bpf_insn s16[] = BC_SWAP(BPF_ALU64, 16, 0), s32[] = BC_SWAP(BPF_ALU64, 32, 0), s64[] = BC_SWAP(BPF_ALU64, 64, 32), le16[] = BC_SWAP(BPF_ALU, 16, 0);
    BC_RUN("bswap16", s16, 0x4433);
    BC_RUN("bswap32", s32, 0x44332211);
    BC_RUN("bswap64", s64, 0x44332211);
    BC_RUN("le16", le16, 0x3344);
    struct bpf_insn sx[] = { BC_MOVK(1, 0x80), INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 0, 1, 8, 0),
        INSN_RAW(BPF_ALU64 | BPF_RSH | BPF_K, 0, 0, 0, 56), BC_EXIT };
    BC_RUN("movsx8", sx, 0xff);
    struct bpf_insn sxm[] = { BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 5, 0),
        INSN_RAW(BPF_ST | BPF_MEM | BPF_DW, 0, 0, 0, 0x8000), INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 1, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 0, 1, 16, 0), INSN_RAW(BPF_ALU64 | BPF_RSH | BPF_K, 0, 0, 0, 48), BC_EXIT,
        BC_MOVK(0, 1), BC_EXIT };
    BC_RUN("movsx16_after_map", sxm, 0xffff);
    struct bpf_insn loop[] = { BC_MOVK(1, 5), INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 1), BC_EXIT,
        INSN_RAW(BPF_ALU64 | BPF_SUB | BPF_K, 1, 0, 0, 1), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 1, 0, 1, 0),
        INSN_RAW(BPF_JMP | BPF_JA, 0, 0, -3, 0), BC_MOVK(0, 42), BC_EXIT };
    BC_RUN("loop_to_function_entry", loop, 42);
    close(m);
    report_case("ebpf_program_results", ok, det);
}

/* Programs see the map's own values, not copies: programs on several CPUs
 * count every run, a program that only reads neither undoes an update nor
 * brings a deleted key back, and a 32-bit compare-and-exchange compares the
 * low half of R0. Each map type runs with and without a helper call other than
 * the lookup, since Levia executes the two kinds of program differently. */
struct bcat_arg { int prog, calls; unsigned repeat; pthread_barrier_t *start; long err; volatile int *stop; };
static void *bcat_run(void *v) {
    struct bcat_arg *w = v;
    unsigned char pkt[64] = {0};
    pthread_barrier_wait(w->start);
    for (int i = 0; w->stop ? !*w->stop : i < w->calls; i++) {
        union bpf_attr a;
        memset(&a, 0, sizeof(a));
        a.test.prog_fd = w->prog;
        a.test.data_in = (uint64_t)(uintptr_t)pkt;
        a.test.data_size_in = sizeof(pkt);
        a.test.repeat = w->repeat;
        if (bc_bpf(BPF_PROG_TEST_RUN, &a)) w->err = errno;
    }
    return NULL;
}
static long bcat_elem(int cmd, int m, unsigned key, uint64_t *val) {
    union bpf_attr a;
    memset(&a, 0, sizeof(a));
    a.map_fd = m;
    a.key = (uint64_t)(uintptr_t)&key;
    if (cmd != BPF_MAP_DELETE_ELEM) a.value = (uint64_t)(uintptr_t)val;
    return bc_bpf(cmd, &a) ? -errno : 0;
}
#define BCAT_NOP BC_MOVK(7, 0)
#define BCAT_HELPER INSN_RAW(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_get_socket_cookie)
/* r2 = the value's address, r0 = 1 << 32 | 5, cmpxchg32 with 9 */
#define BCAT_CX(d) BC_MOVX(2, d), BC_MOVK(1, 9), BC_MOVK(0, 1), INSN_RAW(BPF_ALU64 | BPF_LSH | BPF_K, 0, 0, 0, 32), \
        INSN_RAW(BPF_ALU64 | BPF_OR | BPF_K, 0, 0, 0, 5), INSN_RAW(BPF_STX | BPF_ATOMIC | BPF_W, 2, 1, 0, BPF_CMPXCHG)
#define BCAT_LOAD(p) bc_load(BPF_PROG_TYPE_SOCKET_FILTER, p, sizeof(p) / sizeof((p)[0]))
static void case_ebpf_atomics(void) {
    char det[900] = "";
    int dl = 0, ok = 1;
    static const struct { int type; const char *name; } T[] = {
        { BPF_MAP_TYPE_ARRAY, "array" }, { BPF_MAP_TYPE_HASH, "hash" }, { BPF_MAP_TYPE_LRU_HASH, "lru_hash" } };
    pthread_barrier_t start;
    for (int t = 0; t < 6; t++) {
        char name[32];
        snprintf(name, sizeof(name), "%s%s", T[t / 2].name, t % 2 ? "+helper" : "");
        struct bpf_insn pre = t % 2 ? (struct bpf_insn)BCAT_HELPER : (struct bpf_insn)BCAT_NOP;
        int m = bc_map(T[t / 2].type);
        uint64_t v = 0;
        if (m < 0 || bcat_elem(BPF_MAP_UPDATE_ELEM, m, 0, &v)) { B40_CHK(0, "%s: map; ", name); if (m >= 0) close(m); continue; }
        for (int w32 = 0; w32 < 2; w32++) {
            struct bpf_insn add[] = { pre, BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 2, 0), BC_MOVK(1, 1),
                INSN_RAW(BPF_STX | BPF_ATOMIC | (w32 ? BPF_W : BPF_DW), 0, 1, 0, BPF_ADD), BC_MOVK(0, 0), BC_EXIT };
            int fd = BCAT_LOAD(add);
            B40_CHK(fd >= 0, "%s: load %d; ", name, fd);
            v = 0;
            bcat_elem(BPF_MAP_UPDATE_ELEM, m, 0, &v);
            struct bcat_arg w[3];
            pthread_t th[3];
            pthread_barrier_init(&start, NULL, 3);
            for (int i = 0; i < 3; i++) { w[i] = (struct bcat_arg){ fd, 20, 1000, &start, 0, NULL }; pthread_create(&th[i], NULL, bcat_run, &w[i]); }
            for (int i = 0; i < 3; i++) { pthread_join(th[i], NULL); B40_CHK(w[i].err == 0, "%s: run errno %ld; ", name, w[i].err); }
            pthread_barrier_destroy(&start);
            bcat_elem(BPF_MAP_LOOKUP_ELEM, m, 0, &v);
            B40_CHK(v == 60000, "%s: %llu of 60000 %s adds; ", name, (unsigned long long)v, w32 ? "32-bit" : "64-bit");
            if (fd >= 0) close(fd);
        }
        v = 5;
        bcat_elem(BPF_MAP_UPDATE_ELEM, m, 0, &v);
        struct bpf_insn cx[] = { pre, BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 6, 0), BCAT_CX(0), BC_EXIT };
        long r = bc_run(cx, sizeof(cx) / sizeof(cx[0]));
        bcat_elem(BPF_MAP_LOOKUP_ELEM, m, 0, &v);
        B40_CHK(r == 5 && v == 9, "%s: cmpxchg32 returned %ld, left %llu; ", name, r, (unsigned long long)v);
        struct bpf_insn rd[] = { pre, BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 1, 0),
            INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 1, 0, 0, 0), BC_MOVK(0, 0), BC_EXIT };
        volatile int stop = 0;
        struct bcat_arg w = { BCAT_LOAD(rd), 0, 100, &start, 0, &stop };
        pthread_t th;
        int undone = 0, back = 0;
        pthread_barrier_init(&start, NULL, 2);
        pthread_create(&th, NULL, bcat_run, &w);
        pthread_barrier_wait(&start);
        for (int i = 0; i < 3000; i++) {
            uint64_t x = 1000 + i, y = 0;
            bcat_elem(BPF_MAP_UPDATE_ELEM, m, 0, &x);
            for (volatile int d = 0; d < 300; d++) {}
            undone += bcat_elem(BPF_MAP_LOOKUP_ELEM, m, 0, &y) != 0 || y != x;
            if (t < 2) continue;
            if (bcat_elem(BPF_MAP_DELETE_ELEM, m, 0, NULL)) back++;
            for (volatile int d = 0; d < 300; d++) {}
            back += bcat_elem(BPF_MAP_LOOKUP_ELEM, m, 0, &y) == 0;
        }
        stop = 1;
        pthread_join(th, NULL);
        pthread_barrier_destroy(&start);
        B40_CHK(w.err == 0 && undone == 0 && back == 0, "%s: reader errno %ld, %d updates undone, %d deleted keys back; ", name, w.err, undone, back);
        if (w.prog >= 0) close(w.prog);
        close(m);
    }
    struct bpf_insn st[] = { INSN_RAW(BPF_ST | BPF_MEM | BPF_DW, 10, 0, -8, 5), BC_MOVX(6, 10), INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 6, 0, 0, -8),
        BCAT_CX(6), INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 1, 10, -8, 0), INSN_RAW(BPF_ALU64 | BPF_LSH | BPF_K, 1, 0, 0, 8),
        INSN_RAW(BPF_ALU64 | BPF_OR | BPF_X, 0, 1, 0, 0), BC_EXIT };
    BC_RUN("stack cmpxchg32", st, 0x905);
    /* the repeat count is not cut short */
    int m = bc_map(BPF_MAP_TYPE_ARRAY);
    struct bpf_insn one[] = { BC_LOOKUP(m), INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 2, 0), BC_MOVK(1, 1),
        INSN_RAW(BPF_STX | BPF_ATOMIC | BPF_DW, 0, 1, 0, BPF_ADD), BC_MOVK(0, 0), BC_EXIT };
    pthread_barrier_init(&start, NULL, 1);
    struct bcat_arg w = { BCAT_LOAD(one), 1, 5000, &start, 0, NULL };
    bcat_run(&w);
    pthread_barrier_destroy(&start);
    uint64_t v = 0;
    bcat_elem(BPF_MAP_LOOKUP_ELEM, m, 0, &v);
    B40_CHK(w.err == 0 && v == 5000, "repeat 5000 ran %llu times (errno %ld); ", (unsigned long long)v, w.err);
    if (w.prog >= 0) close(w.prog);
    if (m >= 0) close(m);
    report_case("ebpf_atomics", ok, dl ? det : "3 map types, with and without a helper");
}

static double cc_ts(clockid_t c) { struct timespec x; clock_gettime(c, &x); return x.tv_sec + x.tv_nsec / 1e9; }

/* /proc/meminfo while other CPUs keep the page cache busy: Cached, Mapped and
 * MemAvailable must not drop because its lock is taken. b104 read Cached=0
 * and Mapped=0 on Android that way. */
static volatile int mbc_stop;
static void *mbc_churn(void *arg) {
    char path[64];
    static char buf[1 << 16];
    snprintf(path, sizeof(path), "/tmp/rm_mbc%d", (int)(long)arg);
    while (!mbc_stop) {
        int fd = open(path, O_CREAT | O_RDWR | O_TRUNC, 0600);
        if (fd < 0) break;
        for (int i = 0; i < 16; i++) if (write(fd, buf, sizeof(buf)) < 0) break;
        /* faults on a shared mapping take the page cache's lock */
        volatile char *m = mmap(NULL, 1 << 20, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        if (m != MAP_FAILED) {
            for (int i = 0; i < 1 << 20; i += 4096) m[i] = 1;
            munmap((void *)m, 1 << 20);
        }
        close(fd);
    }
    unlink(path);
    return NULL;
}
static long mbc_field(const char *name) {
    char buf[4096];
    int m = open("/proc/meminfo", O_RDONLY);
    ssize_t n = read(m, buf, sizeof(buf) - 1);
    close(m);
    if (n <= 0) return -1;
    buf[n] = 0;
    char *c = strstr(buf, name);
    return c ? atol(c + strlen(name)) : -1;
}
static void case_meminfo_busy_cache(void) {
    char det[320] = "";
    int dl = 0, ok = 1, reads = 0, low = 0;
    long c0 = mbc_field("\nCached:"), s0 = mbc_field("\nShmem:"), min = -1;
    mkdir("/tmp", 0777);
    int fd = open("/tmp/rm_mbc_keep", O_CREAT | O_RDWR | O_TRUNC, 0600);
    static char block[1 << 20];
    memset(block, 1, sizeof(block));
    for (int i = 0; i < 16; i++) if (write(fd, block, sizeof(block)) != sizeof(block)) { report_case("meminfo_busy_cache", 0, "write"); return; }
    /* the rootfs is a tmpfs: its pages are Shmem, and Cached with it */
    long c1 = mbc_field("\nCached:"), s1 = mbc_field("\nShmem:");
    B40_CHK(c1 - c0 >= 16000 && s1 - s0 >= 16000, "16384 kB written to tmpfs: Cached +%ld Shmem +%ld; ", c1 - c0, s1 - s0);
    volatile char *map = mmap(NULL, 16 << 20, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (map != MAP_FAILED) for (int i = 0; i < 16 << 20; i += 4096) map[i] = 2;
    long quiet = mbc_field("\nCached:");
    pthread_t th[3];
    mbc_stop = 0;
    for (long i = 0; i < 3; i++) pthread_create(&th[i], NULL, mbc_churn, (void *)i);
    double end = cc_ts(CLOCK_MONOTONIC) + 4.0;
    while (cc_ts(CLOCK_MONOTONIC) < end) {
        long kb = mbc_field("\nCached:");
        if (min < 0 || kb < min) min = kb;
        if (kb < quiet - 1024) low++;
        reads++;
    }
    mbc_stop = 1;
    for (int i = 0; i < 3; i++) pthread_join(th[i], NULL);
    close(fd);
    unlink("/tmp/rm_mbc_keep");
    if (map != MAP_FAILED) munmap((void *)map, 16 << 20);
    long s2 = mbc_field("\nShmem:");
    B40_CHK(reads > 100 && low == 0, "%d of %d reads under the quiet %ld kB cached, lowest %ld; ", low, reads, quiet, min);
    B40_CHK(s2 - s0 <= 2048, "Shmem +%ld after the unlink; ", s2 - s0);
    report_case("meminfo_busy_cache", ok, det);
}

/* The order of the xattr calls' errors (path_setxattrat(), setxattr_copy()):
 * flags, name, size and the value come before the file is looked up. */
/* What one BINDER_WRITE_READ returned: how many completions and requests, and
 * the last request. */
struct brx { int complete, txn, dead, other; uint32_t last; struct binder_transaction_data t; };

static int binder_wr(int fd, const void *wb, size_t wn, struct brx *out) {
    uint8_t rb[512];
    struct binder_write_read wr = {0};
    memset(out, 0, sizeof *out);
    wr.write_buffer = (uintptr_t)wb;
    wr.write_size = wn;
    wr.read_buffer = (uintptr_t)rb;
    wr.read_size = sizeof rb;
    if (ioctl(fd, BINDER_WRITE_READ, &wr) != 0) return -errno;
    for (size_t o = 0; o + 4 <= wr.read_consumed;) {
        uint32_t c;
        memcpy(&c, rb + o, 4);
        o += 4;
        if (c == BR_TRANSACTION_COMPLETE) out->complete++;
        else if (c == BR_TRANSACTION) {
            out->txn++;
            memcpy(&out->t, rb + o, sizeof out->t);
        } else if (c != BR_NOOP) {
            out->other++;
            out->last = c;
            if (c == BR_DEAD_BINDER) out->dead++;
        }
        o += _IOC_SIZE(c);
    }
    return 0;
}

/* Read until a request comes: a node's reference counts are asked for first. */
static int binder_next_txn(int fd, const void *wb, size_t wn, struct brx *out) {
    int e = binder_wr(fd, wb, wn, out);
    for (int i = 0; i < 8 && e == 0 && out->txn == 0; i++) e = binder_wr(fd, NULL, 0, out);
    return e;
}

static size_t binder_oneway(uint8_t *b, uint32_t handle, uint32_t code, struct flat_binder_object *obj, binder_size_t *off) {
    struct binder_transaction_data t = {0};
    uint32_t c = BC_TRANSACTION;
    t.target.handle = handle;
    t.code = code;
    t.flags = TF_ONE_WAY;
    if (obj) {
        t.data_size = sizeof *obj;
        t.offsets_size = sizeof *off;
        t.data.ptr.buffer = (uintptr_t)obj;
        t.data.ptr.offsets = (uintptr_t)off;
    }
    memcpy(b, &c, 4);
    memcpy(b + 4, &t, sizeof t);
    return 4 + sizeof t;
}

static int binder_test_dev(void) {
    int fd = open("/dev/rm_binderfs/rm", O_RDWR | O_CLOEXEC);
    if (fd >= 0 && mmap(NULL, 131072, PROT_READ, MAP_PRIVATE, fd, 0) == MAP_FAILED) return -1;
    return fd;
}

/* Every mount is a binderfs of its own, so only the first process mounts. */
static int binder_test_open(void) {
    mkdir("/dev/rm_binderfs", 0755);
    if (mount("binder", "/dev/rm_binderfs", "binder", 0, NULL) != 0 && errno != EBUSY) return -1;
    int ctl = open("/dev/rm_binderfs/binder-control", O_RDWR | O_CLOEXEC);
    struct binderfs_device d = {0};
    strcpy(d.name, "rm");
    if (ctl < 0 || (ioctl(ctl, BINDER_CTL_ADD, &d) != 0 && errno != EEXIST)) return -1;
    close(ctl);
    return binder_test_dev();
}

/* A looper thread that makes a one-way call while a request is queued for its
 * process gets only the call's completion: Linux decides once per read, before
 * taking anything, whether the thread may take the process's work. A request
 * added behind the completion runs at the thread's next binder call, under
 * whatever locks it holds by then. It comes with the next read. */
static void case_binder_oneway_read(void) {
    char det[256];
    int up[2], down[2], st = 0;
    char c;
    uint8_t b[512];
    struct brx r, r2, r3;
    int fd = binder_test_open();
    if (fd < 0 || ioctl(fd, BINDER_SET_CONTEXT_MGR, 0) != 0 || pipe(up) || pipe(down)) {
        snprintf(det, sizeof det, "setup errno=%d", errno);
        report_case("binder_oneway_read", 0, det);
        return;
    }
    pid_t pid = fork();
    if (pid == 0) {
        alarm(20);
        close(fd);
        close(up[0]);
        close(down[1]);
        fd = binder_test_dev();
        struct flat_binder_object o = {0};
        binder_size_t off = 0;
        o.hdr.type = BINDER_TYPE_BINDER;
        o.binder = o.cookie = 0x1000;
        size_t n = binder_oneway(b, 0, 1, &o, &off);
        if (fd < 0 || binder_wr(fd, b, n, &r) != 0 || write(up[1], "a", 1) != 1) _exit(1);
        if (read(down[0], &c, 1) != 1) _exit(2);
        n = binder_oneway(b, 0, 2, NULL, NULL);
        if (binder_wr(fd, b, n, &r) != 0 || write(up[1], "b", 1) != 1) _exit(3);
        if (read(down[0], &c, 1) != 1) _exit(4);
        _exit(0);
    }
    close(up[1]);
    close(down[0]);
    uint32_t enter = BC_ENTER_LOOPER;
    int e1 = -1, e2 = -1, e3 = -1;
    memset(&r, 0, sizeof r);
    memset(&r2, 0, sizeof r2);
    memset(&r3, 0, sizeof r3);
    if (read(up[0], &c, 1) == 1 && (e1 = binder_next_txn(fd, &enter, 4, &r)) == 0 && r.txn == 1 && r.t.data_size >= sizeof(struct flat_binder_object)) {
        struct flat_binder_object o;
        memcpy(&o, (void *)(uintptr_t)r.t.data.ptr.buffer, sizeof o);
        size_t n = 0;
        uint32_t cmd = BC_ACQUIRE;
        memcpy(b, &cmd, 4);
        memcpy(b + 4, &o.handle, 4);
        cmd = BC_FREE_BUFFER;
        memcpy(b + 8, &cmd, 4);
        memcpy(b + 12, &r.t.data.ptr.buffer, 8);
        struct binder_write_read wr = {0};
        wr.write_buffer = (uintptr_t)b;
        wr.write_size = 20;
        if (ioctl(fd, BINDER_WRITE_READ, &wr) == 0 && write(down[1], "a", 1) == 1 && read(up[0], &c, 1) == 1) {
            n = binder_oneway(b, o.handle, 7, NULL, NULL);
            e2 = binder_wr(fd, b, n, &r2);
            fcntl(fd, F_SETFL, O_RDWR | O_NONBLOCK);
            e3 = binder_next_txn(fd, NULL, 0, &r3);
        }
    }
    if (write(down[1], "b", 1) != 1) e3 = -1;
    kill(pid, SIGKILL);
    waitpid(pid, &st, 0);
    close(fd);
    int ok = e1 == 0 && e2 == 0 && r2.complete == 1 && r2.txn == 0 && e3 == 0 && r3.txn == 1 && r3.t.code == 2;
    snprintf(det, sizeof det, "first=%d/%d call=%d complete=%d requests=%d code=%u other=%d/%#x next=%d requests=%d code=%u",
             e1, r.txn, e2, r2.complete, r2.txn, r2.t.code, r2.other, r2.last, e3, r3.txn, r3.t.code);
    report_case("binder_oneway_read", ok, det);
}

/* Keep the object a request brought: take a reference on its handle, ask for a
 * death notice if there is a cookie, and free the request's buffer. */
static int binder_take(int fd, struct brx *r, uint64_t cookie, uint32_t *handle) {
    uint8_t b[64];
    struct flat_binder_object o;
    struct binder_write_read wr = {0};
    uint32_t cmd = BC_ACQUIRE;
    size_t n = 8;
    memcpy(&o, (void *)(uintptr_t)r->t.data.ptr.buffer, sizeof o);
    *handle = o.handle;
    memcpy(b, &cmd, 4);
    memcpy(b + 4, &o.handle, 4);
    if (cookie) {
        cmd = BC_REQUEST_DEATH_NOTIFICATION;
        memcpy(b + 8, &cmd, 4);
        memcpy(b + 12, &o.handle, 4);
        memcpy(b + 16, &cookie, 8);
        n = 24;
    }
    cmd = BC_FREE_BUFFER;
    memcpy(b + n, &cmd, 4);
    memcpy(b + n + 4, &r->t.data.ptr.buffer, 8);
    wr.write_buffer = (uintptr_t)b;
    wr.write_size = n + 12;
    return ioctl(fd, BINDER_WRITE_READ, &wr) == 0 ? 0 : -errno;
}

/* One BR_DEAD_BINDER ends a read ("DEAD_BINDER notifications can cause
 * transactions", binder_thread_read()), and a notice asked for on a dead node
 * is work for the process, not the asking thread. b120 returned both notices
 * in one read, and libbinder ran the second one's handler inside the first's
 * call: mediaserver deadlocked on ResourceManagerService's lock. */
static void case_binder_death_read(void) {
    char det[256];
    int up[2], st = 0, e = 0, ok = 0;
    uint8_t b[512];
    struct brx r, r1, r2, r3, r4;
    uint32_t handle[2] = {0, 0}, cmd, enter = BC_ENTER_LOOPER;
    memset(&r1, 0, sizeof r1);
    r2 = r3 = r4 = r1;
    int fd = binder_test_open(), e0;
    if (fd < 0 || pipe(up) || (e0 = binder_wr(fd, b, binder_oneway(b, 0, 1, NULL, NULL), &r)) != 0 || ioctl(fd, BINDER_SET_CONTEXT_MGR, 0) != 0) {
        snprintf(det, sizeof det, "setup errno=%d", errno);
        report_case("binder_death_read", 0, det);
        return;
    }
    uint32_t nomgr = r.last;
    pid_t pid = fork();
    if (pid == 0) {
        alarm(20);
        close(fd);
        fd = binder_test_dev();
        for (int i = 0; i < 2; i++) {
            struct flat_binder_object o = {0};
            binder_size_t off = 0;
            o.hdr.type = BINDER_TYPE_BINDER;
            o.binder = o.cookie = 0x1000 * (i + 1);
            size_t n = binder_oneway(b, 0, 1, &o, &off);
            if (fd < 0 || binder_wr(fd, b, n, &r) != 0) _exit(1);
        }
        pause();
        _exit(0);
    }
    for (int i = 0; i < 2 && e == 0; i++) {
        e = binder_next_txn(fd, i ? NULL : &enter, i ? 0 : 4, &r);
        if (e || r.txn != 1 || r.t.data_size < sizeof(struct flat_binder_object)) { e = e ? e : -1; break; }
        e = binder_take(fd, &r, 0x11 * (i + 1), &handle[i]);
    }
    kill(pid, SIGKILL);
    waitpid(pid, &st, 0);
    struct pollfd pf = {.fd = fd, .events = POLLIN};
    poll(&pf, 1, 5000); /* the release runs from a work queue */
    usleep(100000);
    fcntl(fd, F_SETFL, O_RDWR | O_NONBLOCK);
    if (e == 0) {
        int e1 = binder_wr(fd, NULL, 0, &r1), e2 = binder_wr(fd, NULL, 0, &r2);
        for (int i = 0; i < 500 && e2 == -EAGAIN; i++) usleep(10000), e2 = binder_wr(fd, NULL, 0, &r2);
        int e5 = binder_wr(fd, NULL, 0, &r);
        /* a second notice for the first node, which is dead by now */
        uint64_t cookie = 0x11;
        cmd = BC_DEAD_BINDER_DONE;
        memcpy(b, &cmd, 4);
        memcpy(b + 4, &cookie, 8);
        cmd = BC_CLEAR_DEATH_NOTIFICATION;
        memcpy(b + 12, &cmd, 4);
        memcpy(b + 16, &handle[0], 4);
        memcpy(b + 20, &cookie, 8);
        e = binder_wr(fd, b, 28, &r);
        struct binder_write_read wr = {0};
        cookie = 0x33;
        cmd = BC_REQUEST_DEATH_NOTIFICATION;
        memcpy(b, &cmd, 4);
        memcpy(b + 4, &handle[0], 4);
        memcpy(b + 8, &cookie, 8);
        wr.write_buffer = (uintptr_t)b;
        wr.write_size = 16;
        if (ioctl(fd, BINDER_WRITE_READ, &wr) != 0) e = -errno;
        int e3 = binder_wr(fd, b, binder_oneway(b, handle[1], 7, NULL, NULL), &r3);
        int e4 = binder_wr(fd, NULL, 0, &r4);
        ok = e == 0 && nomgr == BR_DEAD_REPLY && e1 == 0 && e2 == 0 && e5 == -EAGAIN && e3 == 0 && e4 == 0 && r1.dead == 1 && r2.dead == 1 && r3.dead == 0 && r3.last == BR_DEAD_REPLY && r4.dead == 1;
        snprintf(det, sizeof det, "e=%d no manager=%#x; notices per read=%d,%d (%d,%d), then %d; call to a dead node: notices=%d last=%#x (%d), next read=%d (%d)", e, nomgr, r1.dead, r2.dead, e1, e2, e5, r3.dead, r3.last, e3, r4.dead, e4);
    } else snprintf(det, sizeof det, "objects: %d", e);
    close(fd);
    report_case("binder_death_read", ok, det);
}

/* A handle to an object whose process died can still be passed on. */
static void case_binder_dead_handle(void) {
    char det[256];
    int up[2], st = 0, e = 0;
    uint8_t b[512];
    struct brx r;
    uint32_t handle[2] = {0, 0}, enter = BC_ENTER_LOOPER, type = 0;
    pid_t pid[2];
    int fd = binder_test_open();
    if (fd < 0 || ioctl(fd, BINDER_SET_CONTEXT_MGR, 0) != 0 || pipe(up)) {
        snprintf(det, sizeof det, "setup errno=%d", errno);
        report_case("binder_dead_handle", 0, det);
        return;
    }
    for (int i = 0; i < 2; i++) {
        pid[i] = fork();
        if (pid[i] == 0) {
            alarm(20);
            close(fd);
            fd = binder_test_dev();
            struct flat_binder_object o = {0};
            binder_size_t off = 0;
            o.hdr.type = BINDER_TYPE_BINDER;
            o.binder = o.cookie = 0x1000;
            if (fd < 0 || binder_wr(fd, b, binder_oneway(b, 0, 1, &o, &off), &r) != 0) _exit(1);
            if (i == 1 && binder_next_txn(fd, &enter, 4, &r) == 0 && r.txn == 1 && r.t.data_size >= sizeof o) {
                memcpy(&o, (void *)(uintptr_t)r.t.data.ptr.buffer, sizeof o);
                type = o.hdr.type;
            }
            if (i == 1 && write(up[1], &type, 4) != 4) _exit(2);
            pause();
            _exit(0);
        }
        if (e == 0) e = binder_next_txn(fd, i ? NULL : &enter, i ? 0 : 4, &r);
        if (e == 0) e = r.txn == 1 && r.t.data_size >= sizeof(struct flat_binder_object) ? binder_take(fd, &r, i ? 0 : 0x11, &handle[i]) : -1;
    }
    kill(pid[0], SIGKILL);
    waitpid(pid[0], &st, 0);
    memset(&r, 0, sizeof r);
    for (int i = 0; i < 8 && e == 0 && r.dead == 0; i++) e = binder_wr(fd, NULL, 0, &r);
    if (e == 0) {
        struct flat_binder_object o = {0};
        binder_size_t off = 0;
        o.hdr.type = BINDER_TYPE_HANDLE;
        o.handle = handle[0];
        e = binder_wr(fd, b, binder_oneway(b, handle[1], 2, &o, &off), &r);
        struct pollfd pf = {.fd = up[0], .events = POLLIN};
        if (poll(&pf, 1, r.complete ? 5000 : 0) == 1 && read(up[0], &type, 4) != 4) type = 1;
    }
    kill(pid[1], SIGKILL);
    waitpid(pid[1], &st, 0);
    close(fd);
    snprintf(det, sizeof det, "e=%d complete=%d other=%#x received type=%#x", e, r.complete, r.last, type);
    report_case("binder_dead_handle", e == 0 && r.complete == 1 && type == BINDER_TYPE_HANDLE, det);
}

/* Descriptors sent in an fd array belong to the buffer: freeing it closes them
 * in the receiver (binder_transaction_buffer_release()). Levia left them open,
 * so every one sent over hwbinder leaked and `dumpsys media.audio_flinger`
 * waited 10 s for the end of its pipe. A single BINDER_TYPE_FD stays open. */
static void case_binder_fd_array(void) {
    char det[256];
    int e = 0, st = 0, held[3] = {-1, -1, -1}, after[3] = {0, 0, 0}, eof = 0, p[2];
    uint8_t b[512];
    struct brx r;
    memset(&r, 0, sizeof r);
    int fd = binder_test_open();
    struct flat_binder_object m = {0};
    m.hdr.type = BINDER_TYPE_BINDER;
    m.flags = FLAT_BINDER_FLAG_ACCEPTS_FDS;
    if (fd < 0 || ioctl(fd, BINDER_SET_CONTEXT_MGR_EXT, &m) != 0 || pipe2(p, O_CLOEXEC)) {
        snprintf(det, sizeof det, "setup errno=%d", errno);
        report_case("binder_fd_array", 0, det);
        return;
    }
    pid_t pid = fork();
    if (pid == 0) {
        alarm(20);
        close(fd);
        fd = binder_test_dev();
        int arr[2] = {p[1], p[1]};
        /* Linux takes a parent at offset 0 for none */
        struct { uint64_t head; struct binder_buffer_object bo; struct binder_fd_array_object fa; struct binder_fd_object fo; } d;
        memset(&d, 0, sizeof d);
        d.bo.hdr.type = BINDER_TYPE_PTR;
        d.bo.buffer = (uintptr_t)arr;
        d.bo.length = sizeof arr;
        d.fa.hdr.type = BINDER_TYPE_FDA;
        d.fa.num_fds = 2;
        d.fo.hdr.type = BINDER_TYPE_FD;
        d.fo.fd = p[1];
        binder_size_t off[3] = {offsetof(__typeof__(d), bo), offsetof(__typeof__(d), fa), offsetof(__typeof__(d), fo)};
        struct binder_transaction_data_sg t;
        memset(&t, 0, sizeof t);
        t.transaction_data.flags = TF_ONE_WAY;
        t.transaction_data.code = 1;
        t.transaction_data.data_size = sizeof d;
        t.transaction_data.offsets_size = sizeof off;
        t.transaction_data.data.ptr.buffer = (uintptr_t)&d;
        t.transaction_data.data.ptr.offsets = (uintptr_t)off;
        t.buffers_size = sizeof arr;
        uint32_t c = BC_TRANSACTION_SG;
        memcpy(b, &c, 4);
        memcpy(b + 4, &t, sizeof t);
        _exit(fd >= 0 && binder_wr(fd, b, 4 + sizeof t, &r) == 0 && r.complete == 1 ? 0 : 1);
    }
    close(p[1]);
    uint32_t enter = BC_ENTER_LOOPER;
    struct pollfd pf = {.fd = fd, .events = POLLIN};
    poll(&pf, 1, 5000);
    fcntl(fd, F_SETFL, O_RDWR | O_NONBLOCK);
    e = binder_next_txn(fd, &enter, 4, &r);
    waitpid(pid, &st, 0);
    if (e == 0 && r.txn == 1) {
        struct binder_buffer_object bo;
        struct binder_fd_object fo;
        const uint8_t *d = (const uint8_t *)(uintptr_t)r.t.data.ptr.buffer + 8;
        memcpy(&bo, d, sizeof bo);
        memcpy(&fo, d + sizeof bo + sizeof(struct binder_fd_array_object), sizeof fo);
        memcpy(held, (void *)(uintptr_t)bo.buffer, 8);
        held[2] = fo.fd;
        for (int i = 0; i < 3; i++) if (fcntl(held[i], F_GETFD) < 0) e = -100 - i;
        uint32_t c = BC_FREE_BUFFER;
        struct binder_write_read wr = {0};
        memcpy(b, &c, 4);
        memcpy(b + 4, &r.t.data.ptr.buffer, 8);
        wr.write_buffer = (uintptr_t)b;
        wr.write_size = 12;
        if (ioctl(fd, BINDER_WRITE_READ, &wr) != 0) e = -errno;
        for (int i = 0; i < 3; i++) after[i] = fcntl(held[i], F_GETFD) >= 0;
        close(held[2]);
        struct pollfd pp = {.fd = p[0], .events = POLLIN};
        eof = poll(&pp, 1, 2000) == 1 && (pp.revents & POLLHUP);
    }
    close(fd);
    close(p[0]);
    snprintf(det, sizeof det, "e=%d requests=%d other=%#x sender=%#x open after free: array=%d,%d single=%d end of pipe=%d", e, r.txn, r.last, st, after[0], after[1], after[2], eof);
    report_case("binder_fd_array", e == 0 && r.txn == 1 && st == 0 && !after[0] && !after[1] && after[2] && eof, det);
}

static void case_xattr_error_order(void) {
    char det[640] = "", longn[300];
    int dl = 0, ok = 1;
    const char *none = "/tmp/rm_xeo_none", *f = "/tmp/rm_xeo_file";
    memset(longn, 'a', sizeof(longn));
    longn[299] = 0;
    mkdir("/tmp", 0777);
    close(open(f, O_CREAT | O_RDWR, 0600));
    char v[4] = "abc";
#define XEO(call, want, what) do { errno = 0; long r_ = (call); int e_ = r_ < 0 ? errno : 0; \
        B40_CHK(e_ == (want), "%s: errno %d, not %d; ", what, e_, want); } while (0)
    XEO(setxattr(none, "user.a", v, 3, 8), EINVAL, "bad flags, no file");
    XEO(setxattr(none, "", v, 3, 0), ERANGE, "empty name, no file");
    XEO(setxattr(none, longn, v, 3, 0), ERANGE, "long name, no file");
    XEO(setxattr(none, "user.a", v, 65537, 0), E2BIG, "big value, no file");
    XEO(setxattr(none, "user.a", (void *)8, 3, 0), EFAULT, "bad value, no file");
    XEO(setxattr(none, "user.a", v, 3, 0), ENOENT, "no file");
    XEO(setxattr(f, longn, v, 65537, 0), ERANGE, "long name, big value");
    XEO(setxattr(f, "", v, 65537, 8), EINVAL, "bad flags, empty name, big value");
    XEO(setxattr(f, "bogus.a", (void *)8, 3, 0), EFAULT, "bad value, unknown prefix");
    XEO(fsetxattr(-1, "", v, 3, 0), ERANGE, "empty name, bad fd");
    XEO(fsetxattr(-1, "user.a", (void *)8, 3, 0), EFAULT, "bad value, bad fd");
    XEO(fsetxattr(-1, "user.a", v, 3, 0), EBADF, "bad fd");
    XEO(getxattr(none, "", v, 3), ERANGE, "get: empty name, no file");
    XEO(fgetxattr(-1, "", v, 3), ERANGE, "get: empty name, bad fd");
    XEO(removexattr(none, ""), ERANGE, "remove: empty name, no file");
    XEO(fremovexattr(-1, ""), ERANGE, "remove: empty name, bad fd");
#undef XEO
    unlink(f);
    report_case("xattr_error_order", ok, det);
}

/* Reads and writes of 1 MiB while free memory has only scattered pages: every
 * other page of an anonymous mapping is given back, and writers blocked on full
 * pipes use up the larger blocks. The kernel must manage with small buffers.
 * b113 needed each buffer in one piece: it evicted the page cache for it, and
 * then panicked (seen on Android as launches that took 7 s, then a dead VM). */
struct frag_writer { int fd; ssize_t ret; int err; };
static void *frag_write(void *arg) {
    struct frag_writer *w = arg;
    static char src[1 << 20];
    w->ret = write(w->fd, src, sizeof(src));
    w->err = errno;
    close(w->fd);
    return NULL;
}
static void case_big_io_fragmented(void) {
    enum { WRITERS = 200, PUNCH_MB = 256 };
    static struct frag_writer w[WRITERS];
    static int rfd[WRITERS];
    static pthread_t th[WRITERS];
    static char data[1 << 20], back[1 << 20];
    char det[320] = "";
    int dl = 0, ok = 1, started = 0, short_pipe = 0, bad_file = 0, err = 0;
    mkdir("/tmp", 0777);
    int fd = open("/tmp/rm_frag", O_CREAT | O_RDWR | O_TRUNC, 0600);
    if (fd < 0 || write(fd, data, sizeof(data)) != sizeof(data)) { report_case("big_io_fragmented", 0, "setup"); return; }
    size_t hog = (size_t)(mbc_field("\nMemAvailable:") / 1024 - 192) << 20;
    char *m = mmap(NULL, hog, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (m == MAP_FAILED) { report_case("big_io_fragmented", 0, "mmap"); return; }
    madvise(m, hog, MADV_NOHUGEPAGE);
    for (size_t i = 0; i < hog; i += 4096) m[i] = 1;
    for (size_t i = 0; i < (size_t)PUNCH_MB << 20; i += 8192) madvise(m + i, 4096, MADV_DONTNEED);
    long free_kb = mbc_field("\nMemFree:");
    pthread_attr_t at;
    pthread_attr_init(&at);
    pthread_attr_setstacksize(&at, 65536);
    for (; started < WRITERS; started++) {
        int p[2];
        if (pipe(p)) break;
        rfd[started] = p[0];
        w[started].fd = p[1];
        if (pthread_create(&th[started], &at, frag_write, &w[started])) { close(p[0]); close(p[1]); break; }
    }
    usleep(300000);
    for (int i = 0; i < 64; i++) {
        memset(data, i + 1, sizeof(data));
        struct iovec v[2] = { { back, 1 << 19 }, { back + (1 << 19), 1 << 19 } };
        ssize_t a = pwrite(fd, data, sizeof(data), 0);
        ssize_t b = i & 1 ? syscall(__NR_preadv, fd, v, 2UL, 0UL, 0UL) : pread(fd, back, sizeof(back), 0);
        if (a != sizeof(data) || b != sizeof(back) || memcmp(data, back, sizeof(data))) { bad_file++; err = errno; }
    }
    for (int i = 0; i < started; i++) {
        size_t got = 0;
        ssize_t n;
        while ((n = read(rfd[i], back, sizeof(back))) > 0) got += n;
        pthread_join(th[i], NULL);
        close(rfd[i]);
        if (got != 1 << 20 || w[i].ret != 1 << 20) { short_pipe++; err = w[i].err; }
    }
    munmap(m, hog);
    close(fd);
    unlink("/tmp/rm_frag");
    B40_CHK(started == WRITERS, "%d of %d writers started; ", started, WRITERS);
    B40_CHK(bad_file == 0, "%d of 64 file round trips failed (errno %d); ", bad_file, err);
    B40_CHK(short_pipe == 0, "%d of %d pipe writes short (errno %d); ", short_pipe, started, err);
    if (ok) snprintf(det, sizeof det, "%zu MB held, %ld MB free in pieces", hog >> 20, free_kb / 1024);
    report_case("big_io_fragmented", ok, det);
}

/* cache_refaults: what a userspace memory killer (Android's lmkd) needs to see
 * the file cache thrash: page scans and refaults in /proc/vmstat, the file LRU
 * and the watermarks in /proc/zoneinfo, and memory PSI events. Needs an ext4
 * disk at /dev/vda; without one the case says so and passes nothing. */
static long crf_vmstat(const char *name) {
    char l[256];
    long v = -1;
    FILE *f = fopen("/proc/vmstat", "r");
    if (!f) return -1;
    while (fgets(l, sizeof l, f)) {
        char n[128];
        long x;
        if (sscanf(l, "%127s %ld", n, &x) == 2 && !strcmp(n, name)) { v = x; break; }
    }
    fclose(f);
    return v;
}
static long crf_scans(void) { return crf_vmstat("pgscan_direct") + crf_vmstat("pgscan_kswapd"); }
/* parsed the way lmkd does: node counters first, then each zone's fields */
static int crf_zoneinfo(long *file, long *high) {
    char l[256], n[128];
    long x;
    int in_node = 0, inact = 0, act = 0;
    FILE *f = fopen("/proc/zoneinfo", "r");
    if (!f) return -1;
    *file = *high = 0;
    while (fgets(l, sizeof l, f)) {
        if (!strncmp(l, "Node", 4)) in_node = 0;
        else if (strstr(l, "per-node stats")) in_node = 1;
        else if (strstr(l, "pages free")) in_node = 0;
        else if (sscanf(l, "%127s %ld", n, &x) == 2) {
            if (in_node && !strcmp(n, "nr_inactive_file")) { *file += x; inact = 1; }
            if (in_node && !strcmp(n, "nr_active_file")) { *file += x; act = 1; }
            if (!in_node && !strcmp(n, "high")) *high += x;
        }
    }
    fclose(f);
    return inact && act ? 0 : -1;
}
static long crf_psi(void) {
    char b[256] = "";
    int fd = open("/proc/pressure/memory", O_RDONLY);
    if (fd < 0) return -1;
    if (read(fd, b, sizeof b - 1) < 0) b[0] = 0;
    close(fd);
    char *p = strstr(b, "total=");
    return p ? atol(p + 6) : -1;
}
/* waits the way lmkd does: a write-only descriptor, a NUL-terminated trigger, epoll */
static volatile int crf_stop, crf_ep_events, crf_ep_err;
static void *crf_epoll(void *arg) {
    int fd = open("/proc/pressure/memory", O_WRONLY | O_CLOEXEC), ep = epoll_create1(EPOLL_CLOEXEC);
    struct epoll_event e = { .events = EPOLLPRI };
    (void)arg;
    if (fd < 0 || write(fd, "some 70000 1000000", 19) != 19 || epoll_ctl(ep, EPOLL_CTL_ADD, fd, &e)) { crf_ep_err = errno; return NULL; }
    while (!crf_stop) if (epoll_wait(ep, &e, 1, 200) == 1 && (e.events & EPOLLPRI)) crf_ep_events++;
    close(ep);
    close(fd);
    return NULL;
}
static void case_cache_refaults(void) {
    enum { FILE_MB = 400 };
    static char block[1 << 20];
    char det[420] = "";
    int dl = 0, ok = 1, events = 0;
    const char *mp = "/tmp/rm_crf";
    mkdir("/tmp", 0777);
    mkdir(mp, 0755);
    if (mount("/dev/vda", mp, "ext4", 0, NULL)) {
        snprintf(det, sizeof det, "no ext4 disk at /dev/vda (errno %d)", errno);
        report_case("cache_refaults", 0, det);
        return;
    }
    int fd = open("/tmp/rm_crf/f", O_CREAT | O_RDWR | O_TRUNC, 0600);
    int bad = fd < 0;
    for (int i = 0; !bad && i < FILE_MB; i++) {
        memset(block, i + 1, sizeof block);
        bad = write(fd, block, sizeof block) != sizeof block;
    }
    if (bad || fsync(fd)) { report_case("cache_refaults", 0, "write"); umount(mp); return; }
    posix_fadvise(fd, 0, 0, POSIX_FADV_DONTNEED);
    /* dropped on request, not reclaimed: reading it back is no refault */
    long r0 = crf_vmstat("workingset_refault_file");
    for (int i = 0; i < 32; i++) if (pread(fd, block, sizeof block, (off_t)i << 20) != sizeof block) bad++;
    long r1 = crf_vmstat("workingset_refault_file");
    B40_CHK(r0 >= 0 && r1 - r0 < 512, "refaults %ld -> %ld without reclaim; ", r0, r1);
    long zf = 0, high = 0, lru = crf_vmstat("nr_inactive_file") + crf_vmstat("nr_active_file");
    int z = crf_zoneinfo(&zf, &high);
    B40_CHK(!z && zf >= 8192 && lru >= 8192 && high > 0, "zoneinfo %d file LRU %ld high %ld, vmstat file LRU %ld; ", z, zf, high, lru);
    struct pollfd psi = { open("/proc/pressure/memory", O_RDWR | O_NONBLOCK), POLLPRI, 0 };
    B40_CHK(psi.fd >= 0 && write(psi.fd, "some 70000 1000000", 19) == 19, "PSI trigger errno %d; ", errno);
    size_t hog = (size_t)(mbc_field("\nMemAvailable:") / 1024 - 200) << 20;
    char *m = mmap(NULL, hog, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    for (size_t i = 0; m != MAP_FAILED && i < hog; i += 4096) m[i] = 1;
    long s0 = crf_scans(), p0 = crf_psi(), min_free = 1L << 40;
    r0 = crf_vmstat("workingset_refault_file");
    volatile unsigned char *map = mmap(NULL, (size_t)FILE_MB << 20, PROT_READ, MAP_SHARED, fd, 0);
    pthread_t th;
    pthread_create(&th, NULL, crf_epoll, NULL);
    double t0 = cc_ts(CLOCK_MONOTONIC);
    for (int pass = 0; pass < 2 || cc_ts(CLOCK_MONOTONIC) - t0 < 4; pass++) {
        for (int i = 0; i < FILE_MB; i++) {
            if (pass & 1) for (int o = 0; o < 1 << 20; o += 4096) bad += map[((size_t)i << 20) + o] != (unsigned char)(i + 1);
            else bad += pread(fd, block, sizeof block, (off_t)i << 20) != sizeof block || block[4096] != (char)(i + 1);
            if (i % 8 == 0) {
                long fr = crf_vmstat("nr_free_pages");
                if (fr < min_free) min_free = fr;
                if (poll(&psi, 1, 0) == 1 && (psi.revents & POLLPRI)) events++;
            }
        }
    }
    double el = cc_ts(CLOCK_MONOTONIC) - t0;
    long p1 = crf_psi();
    crf_stop = 1;
    pthread_join(th, NULL);
    r1 = crf_vmstat("workingset_refault_file");
    long s1 = crf_scans();
    crf_zoneinfo(&zf, &high);
    munmap((void *)map, (size_t)FILE_MB << 20);
    if (m != MAP_FAILED) munmap(m, hog);
    close(psi.fd);
    close(fd);
    unlink("/tmp/rm_crf/f");
    umount(mp);
    B40_CHK(bad == 0, "%d bad reads; ", bad);
    B40_CHK(r1 - r0 > 20000, "refaults +%ld; ", r1 - r0);
    B40_CHK(s1 - s0 > 20000, "scans +%ld; ", s1 - s0);
    B40_CHK(min_free < high, "free never under the high watermark: %ld, %ld; ", min_free, high);
    B40_CHK(events > 0 && events <= el + 2, "%d PSI events in %.1f s, stalled %ld us; ", events, el, p1 - p0);
    B40_CHK(crf_ep_events > 0 && crf_ep_events <= el + 2, "epoll saw %d events, errno %d; ", crf_ep_events, crf_ep_err);
    if (ok) snprintf(det, sizeof det, "refaults +%ld scans +%ld events %d (epoll %d) in %.1f s, stalled %ld us, free %ld of high %ld", r1 - r0, s1 - s0, events, crf_ep_events, el, p1 - p0, min_free, high);
    report_case("cache_refaults", ok, det);
}

/* While clean page cache is left to take, nothing is killed for lack of memory,
 * however many threads fault at once. Linux kills after 16 reclaims in a row
 * without progress; Levia did after one, also when another thread was the one
 * reclaiming. 8 threads fault pages of a file that does not fit in what is
 * left and churn anonymous memory. */
enum { ORC_MB = 400 };
static volatile unsigned char *orc_map;
static int orc_stop, orc_bad;
static void *orc_thread(void *arg) {
    unsigned seed = (unsigned)(uintptr_t)arg * 7919 + 1;
    while (!__atomic_load_n(&orc_stop, __ATOMIC_RELAXED)) {
        size_t at = (size_t)(rand_r(&seed) % ORC_MB) << 20;
        for (int o = 0; o < 1 << 20; o += 4096)
            if (orc_map[at + o] != (unsigned char)((at >> 20) + 1)) __atomic_fetch_add(&orc_bad, 1, __ATOMIC_RELAXED);
        char *a = mmap(NULL, 2 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        for (int o = 0; a != MAP_FAILED && o < 2 << 20; o += 4096) a[o] = 1;
        if (a != MAP_FAILED) munmap(a, 2 << 20);
    }
    return NULL;
}
static void case_oom_reclaimable(void) {
    static char block[1 << 20];
    char det[160];
    const char *mp = "/tmp/rm_orc";
    mkdir("/tmp", 0777);
    mkdir(mp, 0755);
    int fd = mount("/dev/vda", mp, "ext4", 0, NULL) ? -1 : open("/tmp/rm_orc/f", O_CREAT | O_RDWR | O_TRUNC, 0600), bad = fd < 0;
    for (int i = 0; !bad && i < ORC_MB; i++) {
        memset(block, i + 1, sizeof block);
        bad = write(fd, block, sizeof block) != sizeof block;
    }
    if (bad || fsync(fd)) {
        snprintf(det, sizeof det, "file on /dev/vda: errno %d", errno);
        report_case("oom_reclaimable", 0, det);
        umount(mp);
        return;
    }
    posix_fadvise(fd, 0, 0, POSIX_FADV_DONTNEED);
    int st = 0;
    double t0 = cc_ts(CLOCK_MONOTONIC);
    pid_t pid = fork();
    if (pid == 0) {
        size_t hog = (size_t)(mbc_field("\nMemAvailable:") / 1024 - 200) << 20;
        char *m = mmap(NULL, hog, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        for (size_t i = 0; m != MAP_FAILED && i < hog; i += 4096) m[i] = 1;
        orc_map = mmap(NULL, (size_t)ORC_MB << 20, PROT_READ, MAP_SHARED, fd, 0);
        pthread_t th[8];
        for (int i = 0; i < 8; i++) pthread_create(&th[i], NULL, orc_thread, (void *)(uintptr_t)i);
        sleep(8);
        __atomic_store_n(&orc_stop, 1, __ATOMIC_RELAXED);
        for (int i = 0; i < 8; i++) pthread_join(th[i], NULL);
        _exit(m == MAP_FAILED || orc_map == MAP_FAILED ? 2 : orc_bad ? 3 : 0);
    }
    waitpid(pid, &st, 0);
    close(fd);
    unlink("/tmp/rm_orc/f");
    umount(mp);
    snprintf(det, sizeof det, "wait status %#x after %.1f s", st, cc_ts(CLOCK_MONOTONIC) - t0);
    report_case("oom_reclaimable", st == 0, det);
}

/* asid_reuse: a new process never sees the memory of a dead one. The TLB tells
 * processes apart by an address space number, and many CPUs have only 256 (with
 * 65536 this test can't fail). When they run out, a process that is running
 * keeps its own. If it then exited or ran execve(), the number went to a new
 * process at once, with the old memory's entries still in the TLB. */
static void case_asid_reuse(void) {
    enum { NPG = 64, ROUNDS = 40, KEEP = 32 };
    static pid_t ps[256], keep[KEEP];
    char det[200];
    volatile int *go = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    char *m = mmap(NULL, NPG * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (go == MAP_FAILED || m == MAP_FAILED) { report_case("asid_reuse", 0, "mmap"); return; }
    for (int i = 0; i < NPG; i++) *(volatile int *)(m + i * 4096) = 7;
    cpu_set_t was, one;
    sched_getaffinity(0, sizeof was, &was);
    CPU_ZERO(&one); CPU_SET(0, &one);
    sched_setaffinity(0, sizeof one, &one);
    CPU_ZERO(&one); CPU_SET(1, &one);
    int foreign[2] = { 0, 0 }, crashed = 0, failed = 0, st;
    pid_t busy = fork(); /* an idle virtual CPU may move and lose its TLB */
    if (busy == 0) {
        sched_setaffinity(0, sizeof one, &one);
        while (go[2] < 2) {
            if (go[2] != go[3]) {
                /* Levia flushes the TLB when it frees a kernel stack, but keeps
                 * some per CPU: use those up, so that the exit frees none */
                for (int i = 0; i < KEEP; i++) {
                    if (go[2]) {
                        keep[i] = fork();
                        if (keep[i] == 0) for (;;) pause();
                    } else if (keep[i] > 0) {
                        kill(keep[i], SIGKILL);
                        waitpid(keep[i], &st, 0);
                    }
                }
                go[3] = go[2];
            }
            if (go[2]) sched_yield(); else usleep(50);
        }
        _exit(0);
    }
    for (int r = 0; r < 2 * ROUNDS && !failed; r++) {
        int by_exit = r & 1;
        go[0] = go[1] = 0;
        pid_t a = fork();
        if (a == 0) { /* the one that runs while the numbers run out */
            sched_setaffinity(0, sizeof one, &one);
            for (int i = 0; i < NPG; i++) *(volatile int *)(m + i * 4096) = 8;
            go[0] = 1;
            for (int i = 0; !go[1]; i = (i + 1) % NPG) (void)*(volatile int *)(m + i * 4096);
            if (!by_exit) execl("/proc/self/exe", "tr", "--pause-exec-child", (char *)0);
            _exit(0);
        }
        if (a < 0) { failed = 1; break; }
        while (!go[0]) sched_yield();
        for (int k = 0; k < 200; k++) {
            pid_t p = fork();
            if (p == 0) _exit(0);
            if (p > 0) waitpid(p, &st, 0);
        }
        go[2] = 1;
        while (go[3] != 1) sched_yield();
        go[1] = 1;
        usleep(20000);
        memset((void *)(go + 4), 0, 256 * sizeof *go);
        for (int k = 0; k < 256; k++) {
            ps[k] = fork();
            if (ps[k] == 0) {
                sched_setaffinity(0, sizeof one, &one);
                int bad = 0;
                for (int i = 0; i < NPG; i++) bad |= *(volatile int *)(m + i * 4096) != 7;
                go[4 + k] = 1 + bad;
                for (;;) pause(); /* an exit may flush the TLB */
            }
            if (ps[k] < 0) { failed = 1; break; }
            for (int w = 0; !go[4 + k] && w < 20000; w++) sched_yield();
        }
        for (int k = 0; k < 256 && ps[k] > 0; k++) {
            kill(ps[k], SIGKILL);
            waitpid(ps[k], &st, 0);
            if (go[4 + k] == 2) foreign[by_exit]++;
            if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGKILL) crashed++;
        }
        kill(a, SIGKILL);
        waitpid(a, &st, 0);
        go[2] = 0;
        while (go[3] != 0) sched_yield();
    }
    go[2] = 2;
    waitpid(busy, &st, 0);
    sched_setaffinity(0, sizeof was, &was);
    snprintf(det, sizeof det, "%d processes saw the memory of one that ran execve, %d of one that exited, %d crashed%s", foreign[0], foreign[1], crashed, failed ? ", fork failed" : "");
    report_case("asid_reuse", !foreign[0] && !foreign[1] && !crashed && !failed, det);
}

/* mem_available: MemAvailable leaves out the reserve that reclaim keeps free.
 * (Linux counts Buffers in the file lists too; Levia counts them apart.) */
static void case_mem_available(void) {
    char det[200];
    long zf = 0, high = 0;
    crf_zoneinfo(&zf, &high);
    long av = mbc_field("\nMemAvailable:"), fr = mbc_field("\nMemFree:");
    long most = fr - high * 4 + mbc_field("\nActive(file):") + mbc_field("\nInactive(file):") + mbc_field("\nSReclaimable:") + mbc_field("\nBuffers:") + 1024;
    snprintf(det, sizeof det, "MemAvailable %ld kB, at most %ld (free %ld, reserve %ld)", av, most, fr, high * 4);
    report_case("mem_available", high > 0 && av > 0 && av <= most, det);
}

/* reclaim_keeps_hot: with memory short, pages in constant use stay. Levia took
 * mapped file pages in address order and never looked whether they were used:
 * three processes that ran from the same 120 MB lost it again and again to one
 * reading a file, and on Android an app launch took up to 10 s. */
static struct { volatile int stop; volatile long n; volatile long maj; volatile double sum, max; } *rkh;
static void case_reclaim_keeps_hot(void) {
    enum { HOT = 120, COLD = 480, LEFT = 240, NP = 3 }; /* MB: just enough for the hot pages, the reserve and the kernel */
    static char block[1 << 20];
    char det[256];
    const char *mp = "/tmp/rm_rkh";
    mkdir("/tmp", 0777);
    mkdir(mp, 0755);
    int mnt = mount("/dev/vda", mp, "ext4", 0, NULL), bad = mnt != 0;
    int h = open("/tmp/rm_rkh/h", O_CREAT | O_RDWR | O_TRUNC, 0600), c = open("/tmp/rm_rkh/c", O_CREAT | O_RDWR | O_TRUNC, 0600);
    for (int i = 0; !bad && i < HOT + COLD; i++) {
        memset(block, i + 1, sizeof block);
        bad = write(i < HOT ? h : c, block, sizeof block) != sizeof block;
    }
    rkh = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (bad || fsync(h) || fsync(c) || rkh == MAP_FAILED) {
        snprintf(det, sizeof det, "files on /dev/vda: errno %d", errno);
        report_case("reclaim_keeps_hot", 0, det);
        umount(mp);
        return;
    }
    posix_fadvise(h, 0, 0, POSIX_FADV_DONTNEED);
    posix_fadvise(c, 0, 0, POSIX_FADV_DONTNEED);
    size_t hog = (size_t)(mbc_field("\nMemFree:") / 1024 - LEFT) << 20;
    pid_t ps[NP + 1];
    int st, wrong = 0;
    for (int a = 0; a < NP; a++) {
        if ((ps[a] = fork()) == 0) {
            const volatile unsigned char *x = mmap(NULL, HOT << 20, PROT_READ | PROT_EXEC, MAP_PRIVATE, h, 0);
            unsigned s = a + 1;
            int rc = 0;
            for (size_t o = 0; o < (size_t)HOT << 20; o += 4096) rc |= x[o] != (unsigned char)((o >> 20) + 1);
            while (!rkh->stop) {
                double t = cc_ts(CLOCK_MONOTONIC);
                for (int i = 0; i < 64; i++) {
                    size_t o = (size_t)(rand_r(&s) % (HOT * 256)) * 4096;
                    rc |= x[o] != (unsigned char)((o >> 20) + 1);
                }
                t = cc_ts(CLOCK_MONOTONIC) - t;
                if (a == 0) {
                    struct rusage ru;
                    getrusage(RUSAGE_SELF, &ru);
                    rkh->maj = ru.ru_majflt;
                    rkh->n++;
                    rkh->sum += t;
                    if (t > rkh->max) rkh->max = t;
                }
                usleep(2000);
            }
            _exit(rc);
        }
    }
    sleep(1);
    char *m = mmap(NULL, hog, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    for (size_t i = 0; m != MAP_FAILED && i < hog; i += 4096) m[i] = 1;
    if ((ps[NP] = fork()) == 0) {
        int rc = 0;
        if (m != MAP_FAILED) munmap(m, hog);
        for (int i = 0; !rkh->stop; i = (i + 1) % COLD)
            rc |= pread(c, block, sizeof block, (off_t)i << 20) != sizeof block || block[4096] != (char)(HOT + i + 1);
        _exit(rc);
    }
    sleep(1);
    rkh->n = 0;
    rkh->sum = rkh->max = 0;
    long f0 = rkh->maj, s0 = crf_scans();
    sleep(6);
    long f1 = rkh->maj, s1 = crf_scans();
    double avg = rkh->n ? rkh->sum / rkh->n * 1e3 : -1, max = rkh->max * 1e3;
    rkh->stop = 1;
    for (int a = 0; a <= NP; a++) { waitpid(ps[a], &st, 0); wrong |= st; }
    if (m != MAP_FAILED) munmap(m, hog);
    close(h);
    close(c);
    unlink("/tmp/rm_rkh/h");
    unlink("/tmp/rm_rkh/c");
    umount(mp);
    snprintf(det, sizeof det, "hog %zu MB, major faults on hot pages +%ld, scans +%ld, 64 touches avg %.2f ms max %.0f ms, status %#x", hog >> 20, f1 - f0, s1 - s0, avg, max, wrong);
    report_case("reclaim_keeps_hot", m != MAP_FAILED && !wrong && s1 - s0 > 20000 && f1 - f0 < 1000 && avg >= 0 && avg < 1, det);
}

/* proc_status_mem: the memory lines of /proc/<pid>/status. Android's lmkd drops
 * a process it cannot read RssAnon of, so without it nothing is ever killed. */
static long psm_field(const char *path, const char *name, char *all, size_t cap) {
    char b[8192];
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -2;
    ssize_t n = 0, k;
    while (n < (ssize_t)sizeof b - 1 && (k = read(fd, b + n, sizeof b - 1 - n)) > 0) n += k;
    close(fd);
    b[n] = 0;
    if (all) snprintf(all, cap, "%s", b);
    char want[64];
    snprintf(want, sizeof want, "\n%s:", name);
    char *p = strstr(b, want);
    return p ? atol(p + strlen(want)) : -1;
}
static void case_proc_status_mem(void) {
    static const char *names[] = { "VmPeak", "VmSize", "VmLck", "VmPin", "VmHWM", "VmRSS", "RssAnon", "RssFile", "RssShmem", "VmData",
        "VmStk", "VmExe", "VmLib", "VmPTE", "VmSwap", "CoreDumping", "THP_enabled", "untag_mask", "Threads", "Seccomp",
        "Seccomp_filters", "Cpus_allowed", "Mems_allowed", "Mems_allowed_list", "voluntary_ctxt_switches" };
    static char all[8192];
    char det[420] = "", want[64];
    int dl = 0, ok = 1;
    const char *st = "/proc/self/status";
    psm_field(st, "VmRSS", all, sizeof all);
    char *at = all;
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++) {
        snprintf(want, sizeof want, "\n%s:", names[i]);
        char *p = strstr(at, want);
        B40_CHK(p, "no %s after its predecessor; ", names[i]);
        if (p) at = p + 1;
    }
    long a0 = psm_field(st, "RssAnon", NULL, 0), s0 = psm_field(st, "RssShmem", NULL, 0);
    size_t len = 8 << 20;
    char *an = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    char *sh = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    memset(an, 1, len);
    long a1 = psm_field(st, "RssAnon", NULL, 0), s1 = psm_field(st, "RssShmem", NULL, 0);
    B40_CHK(a1 - a0 >= 8000 && a1 - a0 < 9000 && s1 - s0 < 500, "8 MB private: RssAnon +%ld RssShmem +%ld; ", a1 - a0, s1 - s0);
    memset(sh, 1, len);
    long a2 = psm_field(st, "RssAnon", NULL, 0), s2 = psm_field(st, "RssShmem", NULL, 0);
    B40_CHK(s2 - s1 >= 8000 && s2 - s1 < 9000 && a2 - a1 < 500, "8 MB shared: RssAnon +%ld RssShmem +%ld; ", a2 - a1, s2 - s1);
    long f = psm_field(st, "RssFile", all, sizeof all), rss = psm_field(st, "VmRSS", NULL, 0);
    B40_CHK(labs(rss - a2 - s2 - f) <= 64 && f > 0, "VmRSS %ld is not %ld+%ld+%ld; ", rss, a2, f, s2);
    long stk = psm_field(st, "VmStk", NULL, 0), exe = psm_field(st, "VmExe", NULL, 0), pte = psm_field(st, "VmPTE", NULL, 0);
    B40_CHK(stk >= 8 && exe > 0 && pte > 0, "VmStk %ld VmExe %ld VmPTE %ld; ", stk, exe, pte);
    munmap(an, len);
    munmap(sh, len);
    pid_t p = fork();
    if (p == 0) _exit(0);
    siginfo_t si;
    waitid(P_PID, p, &si, WEXITED | WNOWAIT);
    char zp[64];
    snprintf(zp, sizeof zp, "/proc/%d/status", p);
    long zr = psm_field(zp, "VmRSS", NULL, 0), zt = psm_field(zp, "Threads", NULL, 0);
    waitpid(p, NULL, 0);
    B40_CHK(zr == -1 && zt >= 1, "zombie: VmRSS %ld Threads %ld; ", zr, zt);
    report_case("proc_status_mem", ok, det);
}

/* The coarse clocks are at most a tick behind (update_vsyscall() at every
 * timekeeping update), busy or just after an idle sleep, and time() keeps up
 * with CLOCK_REALTIME. b102 updated the vDSO page every 32 ticks and read up
 * to 122 ms behind (p85.c), and pidfd_test's whole-second checks failed. */
static void case_coarse_clock_fresh(void) {
    char det[256] = "";
    int dl = 0, ok = 1;
    double max_rt = 0, max_mono = 0;
    int time_behind = 0, samples = 0;
    for (int i = 0; i < 80; i++) {
        if (i % 8 == 0) usleep(250000); else usleep(10000);
        double r0 = cc_ts(CLOCK_REALTIME);
        double rc = cc_ts(CLOCK_REALTIME_COARSE);
        double m0 = cc_ts(CLOCK_MONOTONIC);
        double mc = cc_ts(CLOCK_MONOTONIC_COARSE);
        if (r0 - rc > max_rt) max_rt = r0 - rc;
        if (m0 - mc > max_mono) max_mono = m0 - mc;
        samples++;
    }
    /* time() against CLOCK_REALTIME across three second boundaries */
    double end = cc_ts(CLOCK_MONOTONIC) + 3.0;
    long tchecks = 0;
    while (cc_ts(CLOCK_MONOTONIC) < end) {
        double r0 = cc_ts(CLOCK_REALTIME);
        time_t tt = time(NULL);
        if ((double)tt < (double)(long)(r0 - 0.025)) time_behind++;
        tchecks++;
        if ((tchecks & 1023) == 0) usleep(20000);
    }
    B40_CHK(max_rt <= 0.025 && max_mono <= 0.025, "coarse lag realtime=%.4f monotonic=%.4f over %d; ", max_rt, max_mono, samples);
    B40_CHK(time_behind == 0, "time() behind CLOCK_REALTIME by over 25 ms in %d of %ld reads; ", time_behind, tchecks);
    report_case("coarse_clock_fresh", ok, det);
}

/* /proc/<pid>/cwd and /proc/<pid>/fd/N name a directory or file removed while
 * in use by the path it had when removed, with " (deleted)" (d_path of an
 * unlinked dentry), including after a rename. */
static int rp_link_is(const char *link, const char *want, char *det, int *dl) {
    char buf[512];
    ssize_t n = readlink(link, buf, sizeof buf - 1);
    if (n < 0) {
        *dl += snprintf(det + *dl, *dl < 512 ? 512 - *dl : 0, "%s: errno=%d; ", want, errno);
        return 0;
    }
    buf[n] = 0;
    if (strcmp(buf, want) != 0) {
        *dl += snprintf(det + *dl, *dl < 512 ? 512 - *dl : 0, "want \"%s\" got \"%s\"; ", want, buf);
        return 0;
    }
    return 1;
}

static void case_removed_paths_deleted(void) {
    char det[512] = "";
    int dl = 0, ok = 1;
    char base[64], p1[96], p2[96], want[160], lk[64];
    snprintf(base, sizeof base, "/tmp/rm_dp_%d", (int)getpid());
    mkdir(base, 0755);
    /* 1. the cwd */
    snprintf(p1, sizeof p1, "%s/d", base);
    mkdir(p1, 0755);
    if (chdir(p1) == 0 && rmdir(p1) == 0) {
        snprintf(want, sizeof want, "%s (deleted)", p1);
        if (!rp_link_is("/proc/self/cwd", want, det, &dl)) ok = 0;
    } else { ok = 0; dl += snprintf(det + dl, sizeof det - dl, "cwd setup errno=%d; ", errno); }
    if (chdir("/") != 0) ok = 0;
    /* 2. an open directory */
    snprintf(p1, sizeof p1, "%s/e", base);
    mkdir(p1, 0755);
    int dfd = open(p1, O_RDONLY | O_DIRECTORY);
    rmdir(p1);
    snprintf(lk, sizeof lk, "/proc/self/fd/%d", dfd);
    snprintf(want, sizeof want, "%s (deleted)", p1);
    if (dfd < 0 || !rp_link_is(lk, want, det, &dl)) ok = 0;
    /* 3. an open file */
    snprintf(p1, sizeof p1, "%s/f", base);
    int ffd = open(p1, O_CREAT | O_RDWR, 0644);
    unlink(p1);
    snprintf(lk, sizeof lk, "/proc/self/fd/%d", ffd);
    snprintf(want, sizeof want, "%s (deleted)", p1);
    if (ffd < 0 || !rp_link_is(lk, want, det, &dl)) ok = 0;
    /* 4. an open directory renamed, then removed */
    snprintf(p1, sizeof p1, "%s/g", base);
    snprintf(p2, sizeof p2, "%s/h", base);
    mkdir(p1, 0755);
    int gfd = open(p1, O_RDONLY | O_DIRECTORY);
    rename(p1, p2);
    rmdir(p2);
    snprintf(lk, sizeof lk, "/proc/self/fd/%d", gfd);
    snprintf(want, sizeof want, "%s (deleted)", p2);
    if (gfd < 0 || !rp_link_is(lk, want, det, &dl)) ok = 0;
    /* 5. an open file renamed, then unlinked */
    snprintf(p1, sizeof p1, "%s/i", base);
    snprintf(p2, sizeof p2, "%s/j", base);
    int ifd = open(p1, O_CREAT | O_RDWR, 0644);
    rename(p1, p2);
    unlink(p2);
    snprintf(lk, sizeof lk, "/proc/self/fd/%d", ifd);
    snprintf(want, sizeof want, "%s (deleted)", p2);
    if (ifd < 0 || !rp_link_is(lk, want, det, &dl)) ok = 0;
    if (dfd >= 0) close(dfd);
    if (ffd >= 0) close(ffd);
    if (gfd >= 0) close(gfd);
    if (ifd >= 0) close(ifd);
    rmdir(base);
    report_case("removed_paths_deleted", ok, det);
}

/* Two wakers at once for one sleeper that keeps moving between CPUs. A waker
 * delayed between finding the sleeper's CPU and reading its state must not
 * queue it a second time (it would run on two CPUs) nor lose its wakeup. */
#define WR_N 6
static _Atomic uint32_t wr_word[WR_N], wr_seen[WR_N];
static _Atomic int wr_tid[WR_N], wr_stop;
static void wr_sig(int s) { (void)s; }
static void *wr_sleeper(void *a) {
    long i = (long)a;
    atomic_store(&wr_tid[i], (int)syscall(SYS_gettid));
    while (!atomic_load(&wr_stop)) {
        uint32_t v = atomic_load(&wr_word[i]);
        if (v == atomic_load(&wr_seen[i])) syscall(SYS_futex, &wr_word[i], FUTEX_WAIT_PRIVATE, v, NULL, NULL, 0);
        atomic_store(&wr_seen[i], v);
    }
    return NULL;
}
static void *wr_waker(void *a) {
    long k = (long)a;
    unsigned r = 7u + (unsigned)k * 977u;
    while (!atomic_load(&wr_stop)) {
        r = r * 1103515245u + 12345u;
        unsigned i = (r >> 16) % WR_N;
        if (k & 1) {
            syscall(SYS_tgkill, getpid(), atomic_load(&wr_tid[i]), SIGUSR1);
        } else {
            atomic_fetch_add(&wr_word[i], 1);
            syscall(SYS_futex, &wr_word[i], FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
        }
    }
    return NULL;
}
static void case_wake_two_wakers(void) {
    struct sigaction sa = { .sa_handler = wr_sig };
    sigaction(SIGUSR1, &sa, NULL);
    const char *e = getenv("WR_SECS");
    int secs = e ? atoi(e) : 3, lost = 0;
    pthread_t s[WR_N], w[6];
    atomic_store(&wr_stop, 0);
    for (long i = 0; i < WR_N; i++) pthread_create(&s[i], NULL, wr_sleeper, (void *)i);
    for (int i = 0; i < WR_N; i++) while (!atomic_load(&wr_tid[i])) usleep(100);
    for (long i = 0; i < 6; i++) pthread_create(&w[i], NULL, wr_waker, (void *)i);
    sleep((unsigned)secs);
    atomic_store(&wr_stop, 1);
    for (int i = 0; i < 6; i++) pthread_join(w[i], NULL);
    /* Every sleeper's last word change was followed by a wake: each must see it. */
    for (int i = 0; i < WR_N; i++) {
        atomic_fetch_add(&wr_word[i], 1);
        syscall(SYS_futex, &wr_word[i], FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
        struct timespec t;
        clock_gettime(CLOCK_REALTIME, &t);
        t.tv_sec += 5;
        if (pthread_timedjoin_np(s[i], NULL, &t)) lost++;
    }
    char det[64];
    snprintf(det, sizeof(det), "%d of %d sleepers never woke", lost, WR_N);
    report_case("wake_two_wakers", !lost, det);
}

/* ---- streams must deliver every byte ------------------------------------ */

#define STREAM_TOTAL (2u << 20)

static int tcp_loop_pair(int s[2]) {
    int l = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    struct ifreq ifr;
    memset(&ifr, 0, sizeof ifr);
    strcpy(ifr.ifr_name, "lo");
    if (!ioctl(l, SIOCGIFFLAGS, &ifr)) { ifr.ifr_flags |= IFF_UP; ioctl(l, SIOCSIFFLAGS, &ifr); }
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t n = sizeof a;
    if (l < 0 || bind(l, (struct sockaddr *)&a, n) || listen(l, 1) || getsockname(l, (struct sockaddr *)&a, &n)) return -1;
    s[1] = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (connect(s[1], (struct sockaddr *)&a, n)) return -1;
    s[0] = accept(l, NULL, NULL);
    close(l);
    return s[0] < 0 ? -1 : 0;
}

/* A blocking write() to a full Unix stream socket goes on when the reader
 * makes room. On Levia the reader's fast path woke only its own peer's queue,
 * while the writer slept on the reader's: any command that wrote more than the
 * buffer to `adb shell` hung. */
static void case_unix_stream_writer_wakes(void) {
    static uint32_t out[STREAM_TOTAL / 4], in[65536 / 4];
    for (unsigned i = 0; i < STREAM_TOTAL / 4; i++) out[i] = i;
    static const struct { int chunk, readsz, nb; } t[] = {
        {4096, 65536, 0}, {65536, 65536, 1}, {1 << 20, 4096, 0}, {65536, 1000, 0}};
    int ok = 1;
    char det[160] = "";
    for (unsigned k = 0; k < sizeof t / sizeof *t && ok; k++) {
        int sv[2];
        if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv)) { ok = 0; break; }
        pid_t p = fork();
        if (!p) {
            close(sv[0]);
            for (size_t o = 0; o < STREAM_TOTAL;) {
                ssize_t r = write(sv[1], (char *)out + o, (size_t)t[k].chunk);
                if (r <= 0) _exit(1);
                o += (size_t)r;
            }
            _exit(0);
        }
        close(sv[1]);
        if (t[k].nb) fcntl(sv[0], F_SETFL, O_NONBLOCK);
        size_t got = 0;
        int bad = 0;
        for (;;) {
            struct pollfd f = {sv[0], POLLIN, 0};
            if (poll(&f, 1, 3000) != 1) break;
            ssize_t r = read(sv[0], in, (size_t)t[k].readsz);
            if (r == 0) break;
            if (r < 0) { if (errno == EAGAIN) continue; break; }
            if (memcmp(in, (char *)out + got, (size_t)r)) bad = 1;
            got += (size_t)r;
        }
        kill(p, SIGKILL);
        waitpid(p, NULL, 0);
        close(sv[0]);
        if (bad || got != STREAM_TOTAL) {
            ok = 0;
            snprintf(det, sizeof det, "chunk=%d read=%d got=%zu of %u bad=%d", t[k].chunk, t[k].readsz, got, STREAM_TOTAL, bad);
        }
    }
    report_case("unix_stream_writer_wakes", ok, det);
}

/* readv() on a stream returns what the first buffers took when there is no
 * more, and a message socket fills all the buffers from one message. Levia
 * returned EAGAIN and lost the bytes: `adb exec-out cat` had holes. */
static void case_readv_keeps_data(void) {
    static const char *nm[] = {"unix", "pipe", "tcp"};
    char w[4096], b[3][4096];
    for (unsigned i = 0; i < sizeof w; i++) w[i] = (char)(i * 7 + i / 256);
    int ok = 1;
    char det[200] = "";
    for (int k = 0; k < 3; k++) {
        int s[2];
        if (k == 0 ? socketpair(AF_UNIX, SOCK_STREAM, 0, s) : k == 1 ? pipe(s) : tcp_loop_pair(s)) {
            ok = 0; snprintf(det, sizeof det, "%s setup errno=%d", nm[k], errno); break;
        }
        fcntl(s[0], F_SETFL, O_NONBLOCK);
        memset(b, 0, sizeof b);
        struct iovec v[3] = {{b[0], 4096}, {b[1], 4096}, {b[2], 4096}};
        ssize_t none = readv(s[0], v, 3);
        int e0 = errno;
        if (write(s[1], w, 4096) != 4096) ok = 0;
        struct pollfd f = {s[0], POLLIN, 0};
        poll(&f, 1, 2000);
        ssize_t r = readv(s[0], v, 3);
        int e = errno;
        if (none != -1 || e0 != EAGAIN || r != 4096 || memcmp(b[0], w, 4096)) {
            ok = 0; snprintf(det, sizeof det, "%s readv=%zd errno=%d empty=%zd/%d", nm[k], r, r < 0 ? e : 0, none, e0);
        }
        close(s[0]); close(s[1]);
        if (!ok) break;
    }
    int s[2];
    if (ok && !socketpair(AF_UNIX, SOCK_SEQPACKET, 0, s)) {
        char m[9] = "";
        struct iovec v[2] = {{m, 4}, {m + 4, 4}};
        if (write(s[1], "abcdefgh", 8) != 8 || write(s[1], "IJKLMNOP", 8) != 8) ok = 0;
        ssize_t r1 = readv(s[0], v, 2);
        if (r1 != 8 || memcmp(m, "abcdefgh", 8)) ok = 0;
        ssize_t r2 = readv(s[0], v, 2);
        if (r2 != 8 || memcmp(m, "IJKLMNOP", 8)) ok = 0;
        if (!ok) snprintf(det, sizeof det, "seqpacket %zd/%zd %.8s", r1, r2, m);
        close(s[0]); close(s[1]);
    }
    report_case("readv_keeps_data", ok, det);
}

/* A shared futex belongs to the memory, not to the address: a wake reaches a
 * waiter in another process that maps the same memory elsewhere. On ashmem it
 * did not, and Android's audio never played (stock has no /dev/ashmem). */
static void case_futex_shared_mappings(void) {
    static const char *nm[] = {"anon", "memfd", "sysv", "ashmem"};
    char det[200] = "";
    int ok = 1, ran = 0;
    for (int k = 0; k < 4 && ok; k++) {
        int fd = -1, id = -1;
        const size_t len = 8192, at = 4096 + 64;
        if (k == 1 && ((fd = (int)syscall(SYS_memfd_create, "fx", 0)) < 0 || ftruncate(fd, len))) { ok = 0; break; }
        if (k == 2 && (id = shmget(IPC_PRIVATE, len, 0600)) < 0) { ok = 0; break; }
        if (k == 3) {
            if ((fd = open("/dev/ashmem", O_RDWR | O_CLOEXEC)) < 0) continue;
            if (ioctl(fd, _IOW(0x77, 3, size_t), len)) { ok = 0; snprintf(det, sizeof det, "ashmem size errno=%d", errno); break; }
        }
        char *m = k == 2 ? shmat(id, NULL, 0) : mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_SHARED | (k ? 0 : MAP_ANONYMOUS), fd, 0);
        if (m == MAP_FAILED) { ok = 0; snprintf(det, sizeof det, "%s map errno=%d", nm[k], errno); break; }
        _Atomic uint32_t *w = (_Atomic uint32_t *)(m + at);
        atomic_store(w, 1);
        pid_t c = fork();
        if (c == 0) {
            char *n = m;
            /* map the futex's page alone, so address and offset both differ */
            if (k == 1 || k == 3) n = (char *)mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 4096) - 4096;
            if (k == 2) n = shmat(id, NULL, 0);
            struct timespec now;
            clock_gettime(CLOCK_MONOTONIC, &now);
            now.tv_sec += 3;
            long r = syscall(SYS_futex, n + at, FUTEX_WAIT_BITSET, 1, &now, NULL, 2);
            _exit(r == 0 ? 0 : errno);
        }
        usleep(200000);
        atomic_store(w, 2);
        long other = syscall(SYS_futex, m + at + 4, FUTEX_WAKE_BITSET, 9, NULL, NULL, 2);
        long bits = syscall(SYS_futex, m + at, FUTEX_WAKE_BITSET, 9, NULL, NULL, 1);
        long woke = syscall(SYS_futex, m + at, FUTEX_WAKE_BITSET, 9, NULL, NULL, 2);
        int st = -1;
        waitpid(c, &st, 0);
        if (other != 0 || bits != 0 || woke != 1 || st != 0) {
            ok = 0; snprintf(det, sizeof det, "%s other=%ld bits=%ld woke=%ld waiter=%d", nm[k], other, bits, woke, WEXITSTATUS(st));
        }
        ran |= 1 << k;
        if (k == 2) { shmdt(m); shmctl(id, IPC_RMID, NULL); } else munmap(m, len);
        if (fd >= 0) close(fd);
    }
    if (ok) snprintf(det, sizeof det, "kinds=%x", ran);
    report_case("futex_shared_mappings", ok, det);
}

/* The memory calls ignore the tag in an address's top byte (untagged_addr()),
 * whatever PR_SET_TAGGED_ADDR_CTRL says; only a new place to map at must have
 * none. Android's allocator tags every heap pointer: keystore2's munlock() of
 * a key failed with ENOMEM. */
static void case_tagged_mm_calls(void) {
    static const struct { const char *nm; int want; } c[] = {
        {"mprotect", 0}, {"mlock", 0}, {"munlock", 0}, {"mlock2", 0}, {"madvise", 0}, {"mincore", 0}, {"msync", 0},
        {"mbind", 0}, {"get_mempolicy", 0}, {"mremap", 0}, {"mmap fixed", ENOMEM}, {"mremap to", EINVAL},
        {"munmap", 0}, {"move_pages", 0}, {"mseal", 0}, {"process_madvise", 0},
    };
    char det[400] = "";
    int ok = 1;
    for (unsigned i = 0; i < sizeof c / sizeof *c; i++) {
        char *m = mmap(NULL, 16384, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        memset(m, 1, 16384);
        uintptr_t g = (uintptr_t)m | (0xb4UL << 56);
        unsigned char vec[4];
        int mode = -1;
        struct iovec v = {(void *)g, 4096};
        long r = -1;
        errno = 0;
        switch (i) {
        case 0: r = syscall(SYS_mprotect, g, 4096, PROT_READ); break;
        case 1: r = syscall(SYS_mlock, g + 8, 100); break;
        case 2: r = syscall(SYS_munlock, g + 8, 100); break;
        case 3: r = syscall(SYS_mlock2, g + 8, 100, 1); break;
        case 4: r = syscall(SYS_madvise, g, 4096, MADV_DONTNEED); break;
        case 5: r = syscall(SYS_mincore, g, 8192, vec); break;
        case 6: r = syscall(SYS_msync, g, 4096, MS_SYNC); break;
        case 7: r = syscall(SYS_mbind, g, 4096, 0, NULL, 0, 0); break;
        case 8: r = syscall(SYS_get_mempolicy, &mode, NULL, 0, g, 2 /* MPOL_F_ADDR */); break;
        case 9: r = syscall(SYS_mremap, g + 8192, 8192, 4096, 0) == (long)(uintptr_t)m + 8192 ? 0 : -1; break;
        case 10: r = syscall(SYS_mmap, g, 4096, PROT_READ, MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) < 0 ? -1 : 0; break;
        case 11: r = syscall(SYS_mremap, m, 4096, 4096, MREMAP_MAYMOVE | MREMAP_FIXED, g + 8192) < 0 ? -1 : 0; break;
        case 12: r = syscall(SYS_munmap, g + 4096, 4096); break;
        case 13: { void *pg = (void *)g; int nst = -1; r = syscall(SYS_move_pages, 0, 1, &pg, NULL, &nst, 0) || nst; if (r) errno = nst < 0 ? -nst : 1; break; }
        case 14: r = syscall(462, g, 4096, 0); break;
        /* its addresses come in memory, and those do need the prctl() */
        case 15: { prctl(55 /* PR_SET_TAGGED_ADDR_CTRL */, 1, 0, 0, 0); int pf = (int)syscall(SYS_pidfd_open, getpid(), 0); r = syscall(440, pf, &v, 1, MADV_COLD, 0) == 4096 ? 0 : -1; int e = errno; close(pf); errno = e; break; }
        }
        int e = r == 0 ? 0 : errno;
        if (e != c[i].want) { ok = 0; snprintf(det + strlen(det), sizeof det - strlen(det), "%s=%d ", c[i].nm, e); }
        munmap(m, 16384);
    }
    report_case("tagged_mm_calls", ok, det);
}

/* sendfile() to a socket that fills up moves the file position only over what
 * was sent, whether the position is the file's own or the caller's. */
static void case_sendfile_short_write(void) {
    static uint32_t out[STREAM_TOTAL / 4], in[STREAM_TOTAL / 4];
    for (unsigned i = 0; i < STREAM_TOTAL / 4; i++) out[i] = i;
    char path[64], det[200] = "";
    int ok = 1;
    snprintf(path, sizeof path, "/tmp/sendfile_short.%d", getpid());
    int fd = open(path, O_RDWR | O_CREAT | O_TRUNC, 0600);
    if (fd < 0 || write(fd, out, STREAM_TOTAL) != STREAM_TOTAL) { report_case("sendfile_short_write", 0, "file"); return; }
    for (int k = 0; k < 4 && ok; k++) {
        /* 0: own position, 1: caller's, to a Unix socket; 2, 3: to a pipe */
        int s[2], own = !(k & 1);
        if (k < 2 ? socketpair(AF_UNIX, SOCK_STREAM, 0, s) : pipe(s)) { ok = 0; break; }
        fcntl(s[0], F_SETFL, O_NONBLOCK);
        fcntl(s[1], F_SETFL, O_NONBLOCK);
        lseek(fd, 0, SEEK_SET);
        off_t pos = 0;
        size_t sent = 0, got = 0;
        int eagain = 0;
        for (int spin = 0; sent < STREAM_TOTAL && spin < 100000; spin++) {
            ssize_t r = sendfile(s[1], fd, own ? NULL : &pos, STREAM_TOTAL - sent);
            if (r < 0 && errno != EAGAIN) { ok = 0; snprintf(det, sizeof det, "k=%d errno=%d", k, errno); break; }
            if (r < 0) eagain++;
            if (r > 0) sent += (size_t)r;
            off_t at = own ? lseek(fd, 0, SEEK_CUR) : pos;
            if ((size_t)at != sent) { ok = 0; snprintf(det, sizeof det, "k=%d sent=%zu position=%lld", k, sent, (long long)at); break; }
            while ((r = read(s[0], (char *)in + got, 30000)) > 0) got += (size_t)r;
        }
        if (ok && (got != STREAM_TOTAL || memcmp(in, out, STREAM_TOTAL))) {
            ok = 0; snprintf(det, sizeof det, "k=%d got=%zu eagain=%d", k, got, eagain);
        }
        close(s[0]); close(s[1]);
    }
    /* an input that cannot be read at a position is refused, unless the output
     * is a pipe: its bytes could not be put back */
    int p[2], s[2];
    if (ok && !pipe(p) && !socketpair(AF_UNIX, SOCK_STREAM, 0, s)) {
        if (write(p[1], "hello", 5) != 5) ok = 0;
        ssize_t r = sendfile(s[1], p[0], NULL, 5);
        int e = errno, left = 0;
        ioctl(p[0], FIONREAD, &left);
        if (r != -1 || e != EINVAL || left != 5) { ok = 0; snprintf(det, sizeof det, "pipe in: %zd errno=%d left=%d", r, r < 0 ? e : 0, left); }
        close(p[0]); close(p[1]); close(s[0]); close(s[1]);
    }
    close(fd);
    unlink(path);
    report_case("sendfile_short_write", ok, det);
}

/* splice() out of a pipe leaves in it what the other end did not take, and
 * splice() into a full pipe takes nothing from the other end. */
static void case_splice_keeps_unsent(void) {
    static uint32_t out[STREAM_TOTAL / 4], in[STREAM_TOTAL / 4];
    for (unsigned i = 0; i < STREAM_TOTAL / 4; i++) out[i] = i;
    char det[200] = "", path[64];
    int ok = 1, p[2], s[2];
    if (pipe2(p, O_NONBLOCK) || socketpair(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK, 0, s)) { report_case("splice_keeps_unsent", 0, "setup"); return; }
    size_t put = 0, got = 0;
    int eagain = 0;
    for (int spin = 0; got < STREAM_TOTAL && spin < 200000; spin++) {
        ssize_t r;
        if (put < STREAM_TOTAL && (r = write(p[1], (char *)out + put, STREAM_TOTAL - put)) > 0) put += (size_t)r;
        r = splice(p[0], NULL, s[1], NULL, 1 << 20, SPLICE_F_NONBLOCK);
        if (r < 0 && errno == EAGAIN) eagain++;
        else if (r < 0) { ok = 0; snprintf(det, sizeof det, "splice errno=%d", errno); break; }
        if (r > 0 && spin % 8) continue;          /* let the socket fill */
        while ((r = read(s[0], (char *)in + got, 50000)) > 0) got += (size_t)r;
    }
    if (ok && (got != STREAM_TOTAL || memcmp(in, out, STREAM_TOTAL) || !eagain)) {
        size_t i = 0;
        while (i < got / 4 && in[i] == out[i]) i++;
        ok = 0; snprintf(det, sizeof det, "to socket: put=%zu got=%zu first bad=%zu eagain=%d", put, got, i * 4, eagain);
    }
    close(s[0]); close(s[1]);
    snprintf(path, sizeof path, "/tmp/splice_unsent.%d", getpid());
    int fd = open(path, O_RDWR | O_CREAT | O_TRUNC, 0600);
    if (ok && fd >= 0) {
        if (write(fd, out, 1 << 20) != 1 << 20) ok = 0;
        lseek(fd, 0, SEEK_SET);
        while (write(p[1], out, 4096) > 0) ;
        ssize_t r = splice(fd, NULL, p[1], NULL, 65536, SPLICE_F_NONBLOCK);
        int e = errno;
        long long at = lseek(fd, 0, SEEK_CUR);
        if (r != -1 || e != EAGAIN || at != 0) { ok = 0; snprintf(det, sizeof det, "into full pipe: %zd errno=%d position=%lld", r, r < 0 ? e : 0, at); }
    }
    if (fd >= 0) close(fd);
    unlink(path);
    close(p[0]); close(p[1]);
    report_case("splice_keeps_unsent", ok, det);
}

/* A write of up to PIPE_BUF bytes that does not fit sleeps until it does. */
static void case_pipe_atomic_write_sleeps(void) {
    int p[2];
    char b[4096] = {0};
    if (pipe2(p, O_NONBLOCK)) { report_case("pipe_atomic_write_sleeps", 0, "pipe"); return; }
    while (write(p[1], b, 4096) == 4096) ;
    /* part of a page is free: too little for the write below */
    if (read(p[0], b, 100) != 100) { report_case("pipe_atomic_write_sleeps", 0, "read"); return; }
    fcntl(p[1], F_SETFL, 0);
    pid_t c = fork();
    if (!c) _exit(write(p[1], b, 4096) == 4096 ? 0 : 1);
    usleep(500000);
    struct rusage ru;
    ssize_t r;
    while ((r = read(p[0], b, 4096)) > 0) ;
    int st = -1;
    wait4(c, &st, 0, &ru);
    long us = (ru.ru_utime.tv_sec + ru.ru_stime.tv_sec) * 1000000L + ru.ru_utime.tv_usec + ru.ru_stime.tv_usec;
    char det[80];
    snprintf(det, sizeof det, "status=%d cpu_us=%ld", st, us);
    report_case("pipe_atomic_write_sleeps", st == 0 && us < 100000, det);
    close(p[0]); close(p[1]);
}

/* A pty whose reader is slow makes the writer wait, or with O_NONBLOCK
 * return short or EAGAIN. Levia took everything and dropped what
 * passed 1 MiB: `adb exec-out cat` of a large file had holes. */
static void case_pty_keeps_data(void) {
    const size_t total = 5u << 20;
    uint32_t *out = malloc(total), *in = malloc(total + 65536);
    char det[200] = "";
    int ok = out && in;
    for (size_t i = 0; ok && i < total / 4; i++) out[i] = (uint32_t)i * 2654435761u;
    for (int k = 0; k < 4 && ok; k++) {
        int from_master = k & 1, nonblock = k & 2;
        int m = posix_openpt(O_RDWR | O_NOCTTY), s = -1;
        struct termios tio;
        if (m < 0 || grantpt(m) || unlockpt(m) || (s = open(ptsname(m), O_RDWR | O_NOCTTY)) < 0 || tcgetattr(s, &tio)) {
            ok = 0; snprintf(det, sizeof det, "setup errno=%d", errno); break;
        }
        cfmakeraw(&tio);
        tcsetattr(s, TCSANOW, &tio);
        int w = from_master ? m : s, r = from_master ? s : m;
        if (nonblock) fcntl(w, F_SETFL, O_NONBLOCK);
        pid_t p = fork();
        if (!p) {
            int full = 0;
            for (size_t o = 0; o < total;) {
                ssize_t n = write(w, (char *)out + o, total - o < 65536 ? total - o : 65536);
                if (n < 0 && errno == EAGAIN) {
                    struct pollfd f = {w, POLLOUT, 0};
                    full = 1;
                    poll(&f, 1, 2000);
                    continue;
                }
                if (n <= 0) _exit(2);
                o += (size_t)n;
            }
            /* keep the pty open until the reader has it all */
            if (nonblock && !full) _exit(3);
            pause();
            _exit(0);
        }
        size_t got = 0;
        usleep(300000);
        while (got < total) {
            struct pollfd f = {r, POLLIN, 0};
            if (poll(&f, 1, 3000) != 1) break;
            ssize_t n = read(r, (char *)in + got, 65536);
            if (n <= 0) break;
            got += (size_t)n;
        }
        int st = 0, early = waitpid(p, &st, WNOHANG) == p;
        if (!early) { kill(p, SIGKILL); waitpid(p, NULL, 0); }
        size_t same = 0;
        while (same < got / 4 && in[same] == out[same]) same++;
        if (got != total || same != total / 4 || early) {
            ok = 0;
            snprintf(det, sizeof det, "%s%s got=%zu of %zu first bad=%zu writer=%x", from_master ? "master->slave" : "slave->master",
                     nonblock ? " nonblock" : "", got, total, same * 4, early ? st : 0);
        }
        close(m); close(s);
    }
    free(out); free(in);
    report_case("pty_keeps_data", ok, det);
}

int main(int argc, char **argv) {
    if (getenv("RM_EXEC_FD")) return rm_exec_report(argc, argv);
    if (argc == 2 && strcmp(argv[1], "--pause-exec-child") == 0) {
        for (;;) pause();
    }
    if (argc == 2 && strcmp(argv[1], "--seccomp-exec-child") == 0) {
        long r = syscall(SYS_getppid);
        return r >= 0 ? 0 : errno;
    }
    if (argc == 4 && strcmp(argv[1], "--keyring-exec-child") == 0)
        return keyring_exec_child(argv[2][0] == '1', argv[3][0] == '1');
    const char *only = argc > 1 ? argv[1] : NULL;
    setvbuf(stdout, NULL, _IONBF, 0);
    loopback_up();
    int saved = ipt_save();
    if (!only || strstr(only, "xt")) {
        run_case("xt_udp_loopback_no_raw_socket", case_xt_udp_loopback_no_raw_socket);
        if (saved == 0) ipt_restore();
        run_case("xt_unsolicited_ack_not_established", case_xt_unsolicited_ack_not_established);
        if (saved == 0) ipt_restore();
        run_case("xt_policy_match", case_xt_policy_match);
        if (saved == 0) ipt_restore();
        run_case("xt_policy_ipsec_loopback", case_xt_policy_ipsec_loopback);
        if (saved == 0) ipt_restore();
    }
    /* before any file bind mount: HAS_NONDIR_MOUNTS turns the unlink fast
     * path off for the rest of the boot */
    if (!only || strstr(only, "sticky")) run_case("sticky_unlink_needs_cap_fowner", case_sticky_unlink_needs_cap_fowner);
    if (!only || strstr(only, "ingress")) run_case("tcp_ingress_filter_before_copy", case_tcp_ingress_filter_before_copy);
    if (!only || strstr(only, "mount")) run_case("mountpoint_ebusy_is_namespace_local", case_mountpoint_ebusy_is_namespace_local);
    if (!only || strstr(only, "weight")) run_case("cpu_weight_high_cgroup_ids", case_cpu_weight_high_cgroup_ids);
    if (!only || strstr(only, "pty")) run_case("pty_slot_release_race", case_pty_slot_release_race);
    if (!only || strstr(only, "hardlink")) run_case("protected_hardlinks", case_protected_hardlinks);
    if (!only || strstr(only, "uring")) run_case("iouring_nop_read_batch", case_iouring_nop_read_batch);
    if (!only || strstr(only, "waitid")) run_case("waitid_nowexited_zombie", case_waitid_nowexited_zombie);
    if (!only || strstr(only, "sigcont")) run_case("kill_sigcont_same_session", case_kill_sigcont_same_session);
    if (!only || strstr(only, "seccomp")) run_case("seccomp_listener_recv_poll", case_seccomp_listener_recv_poll);
    if (!only || strstr(only, "seccomp")) run_case("seccomp_actions_and_flags", case_seccomp_actions_and_flags);
    if (!only || strstr(only, "unixhup")) run_case("unix_shutdown_pollhup", case_unix_shutdown_pollhup);
    if (!only || strstr(only, "errno")) run_case("errno_table", case_errno_table);
    if (!only || strstr(only, "openat2")) run_case("openat2_rename_attack", case_openat2_rename_attack);
    if (!only || strstr(only, "rename")) run_case("rename_file_onto_own_ancestor", case_rename_file_onto_own_ancestor);
    if (!only || strstr(only, "killpriv")) run_case("killpriv_write_and_chown", case_killpriv_write_and_chown);
    if (!only || strstr(only, "securebits")) run_case("securebits_per_thread", case_securebits_per_thread);
    if (!only || strstr(only, "linkat")) run_case("linkat_empty_path_opener_creds", case_linkat_empty_path_opener_creds);
    if (!only || strstr(only, "fsuid")) run_case("setfsuid_drops_cap_fs_set", case_setfsuid_drops_cap_fs_set);
    if (!only || strstr(only, "pidfd")) run_case("pidfd_thread_exit_record", case_pidfd_thread_exit_record);
    if (!only || strstr(only, "linkat")) run_case("linkat_empty_path_flag_relative_name", case_linkat_empty_path_flag_relative_name);
    if (!only || strstr(only, "linkat")) run_case("linkat_empty_path_thread_creds", case_linkat_empty_path_thread_creds);
    if (!only || strstr(only, "dotdot")) run_case("dotdot_from_deleted_dir", case_dotdot_from_deleted_dir);
    if (!only || strstr(only, "atime")) run_case("symlink_follow_updates_atime", case_symlink_follow_updates_atime);
    if (!only || strstr(only, "mremap")) run_case("mremap_shared_anon_sigbus", case_mremap_shared_anon_sigbus);
    if (!only || strstr(only, "tsync")) run_case("seccomp_filters_per_thread", case_seccomp_filters_per_thread);
    if (!only || strstr(only, "addfd")) run_case("seccomp_addfd_send_interrupted", case_seccomp_addfd_send_interrupted);
    if (!only || strstr(only, "bind")) run_case("pidfd_bind_mount", case_pidfd_bind_mount);
    if (!only || strstr(only, "nr_open")) run_case("nr_open_raised", case_nr_open_raised);
    if (!only || strstr(only, "ppoll")) run_case("ppoll_efault_restores_sigmask", case_ppoll_efault_restores_sigmask);
    if (!only || strstr(only, "exec_names")) run_case("exec_names", case_exec_names);
    if (!only || strstr(only, "fd_path")) run_case("fd_path_resolved", case_fd_path_resolved);
    if (!only || strstr(only, "nofile")) run_case("nofile_hard_within_nr_open", case_nofile_hard_within_nr_open);
    if (!only || strstr(only, "clock_tai")) run_case("clock_tai_abs_sleep", case_clock_tai_abs_sleep);
    if (!only || strstr(only, "ptrace_exit")) run_case("ptrace_tracee_exit_reported", case_ptrace_tracee_exit_reported);
    if (!only || strstr(only, "closed_listener")) run_case("seccomp_notif_closed_listener", case_seccomp_notif_closed_listener);
    if (!only || strstr(only, "recv_pid")) run_case("seccomp_notif_recv_pid_ns", case_seccomp_notif_recv_pid_ns);
    if (!only || strstr(only, "reply_then_close")) run_case("seccomp_notif_reply_then_close", case_seccomp_notif_reply_then_close);
    if (!only || strstr(only, "robust_owner_died")) run_case("exit_robust_owner_died_at_join", case_exit_robust_owner_died_at_join);
    if (!only || strstr(only, "tsync_after_leader")) run_case("seccomp_tsync_after_leader_exit", case_seccomp_tsync_after_leader_exit);
    if (!only || strstr(only, "event_exit_before_join")) run_case("ptrace_event_exit_before_join", case_ptrace_event_exit_before_join);
    if (!only || strstr(only, "recv_thread_id")) run_case("seccomp_notif_recv_thread_id", case_seccomp_notif_recv_thread_id);
    if (!only || strstr(only, "moved_task")) run_case("sched_moved_task_runs", case_sched_moved_task_runs);
    if (!only || strstr(only, "wake_two_wakers")) run_case("wake_two_wakers", case_wake_two_wakers);
    if (!only || strstr(only, "1byte_write")) run_case("pipe_poll_sees_1byte_write", case_pipe_poll_sees_1byte_write);
    if (!only || strstr(only, "readlink_bufsiz")) run_case("readlink_bufsiz_einval", case_readlink_bufsiz_einval);
    if (!only || strstr(only, "sigaltstack_mode")) run_case("sigaltstack_mode_and_size", case_sigaltstack_mode_and_size);
    if (!only || strstr(only, "setgroups_order")) run_case("setgroups_order", case_setgroups_order);
    if (!only || strstr(only, "memfd_trunc")) run_case("memfd_trunc_write_sealed", case_memfd_trunc_write_sealed);
    if (!only || strstr(only, "personality_timeout")) run_case("select_sticky_timeouts", case_select_sticky_timeouts);
    if (!only || strstr(only, "mempolicy")) run_case("mempolicy_masks", case_mempolicy_masks);
    if (!only || strstr(only, "session_to_parent")) run_case("keyctl_session_to_parent", case_keyctl_session_to_parent);
    if (!only || strstr(only, "threads_max")) run_case("threads_max_sysctl", case_threads_max_sysctl);
    if (!only || strstr(only, "dgram_close")) run_case("unix_dgram_sender_wakes_on_close", case_unix_dgram_sender_wakes_on_close);
    if (!only || strstr(only, "ppoll_left")) run_case("ppoll_writes_back_time_left", case_ppoll_writes_back_time_left);
    if (!only || strstr(only, "removed_paths")) run_case("removed_paths_deleted", case_removed_paths_deleted);
    if (!only || strstr(only, "dgram_qlen")) run_case("unix_dgram_qlen", case_unix_dgram_qlen);
    if (!only || strstr(only, "dgram_drain")) run_case("unix_dgram_sender_wakes_on_drain", case_unix_dgram_sender_wakes_on_drain);
    if (!only || strstr(only, "dgram_pollout")) run_case("unix_dgram_pollout", case_unix_dgram_pollout);
    if (!only || strstr(only, "map_files")) run_case("proc_map_files", case_proc_map_files);
    if (!only || strstr(only, "fd_rename")) run_case("fd_link_follows_rename", case_fd_link_follows_rename);
    if (!only || strstr(only, "pid_entries")) run_case("proc_pid_entries", case_proc_pid_entries);
    if (!only || strstr(only, "clear_refs")) run_case("proc_clear_refs", case_proc_clear_refs);
    if (!only || strstr(only, "mm_map")) run_case("prctl_mm_map_and_stat", case_prctl_mm_map_and_stat);
    if (!only || strstr(only, "buf_lock")) run_case("so_buf_lock", case_so_buf_lock);
    if (!only || strstr(only, "sigcont")) run_case("sigcont_at_send", case_sigcont_at_send);
    if (!only || strstr(only, "group_stop")) run_case("ptrace_group_stop", case_ptrace_group_stop);
    if (!only || strstr(only, "tracer_exit")) run_case("ptrace_tracer_exit", case_ptrace_tracer_exit);
    if (!only || strstr(only, "orphan")) run_case("orphaned_pgrp", case_orphaned_pgrp);
    if (!only || strstr(only, "task_children")) run_case("task_children", case_task_children);
    if (!only || strstr(only, "gstop_exit")) run_case("ptrace_gstop_exit", case_ptrace_gstop_exit);
    if (!only || strstr(only, "proc_timers")) run_case("proc_timers", case_proc_timers);
    if (!only || strstr(only, "pac_regsets")) run_case("pac_regsets", case_pac_regsets);
    if (!only || strstr(only, "vmsplice_large_iov")) run_case("vmsplice_large_iov", case_vmsplice_large_iov);
    if (!only || strstr(only, "prctl_tid_thp")) run_case("prctl_tid_thp", case_prctl_tid_thp);
    if (!only || strstr(only, "unix_dgram_peek_fds")) run_case("unix_dgram_peek_fds", case_unix_dgram_peek_fds);
    if (!only || strstr(only, "ptrace_kill_wait")) run_case("ptrace_kill_wait", case_ptrace_kill_wait);
    if (!only || strstr(only, "ptrace_exec_leader_wait")) run_case("ptrace_exec_leader_wait", case_ptrace_exec_leader_wait);
    if (!only || strstr(only, "cputime_monotonic")) run_case("cputime_monotonic", case_cputime_monotonic);
    if (!only || strstr(only, "cputime_thread_exit")) run_case("cputime_thread_exit", case_cputime_thread_exit);
    if (!only || strstr(only, "rlimit_cpu_threads")) run_case("rlimit_cpu_threads", case_rlimit_cpu_threads);
    if (!only || strstr(only, "cpu_timer_target")) run_case("cpu_timer_target", case_cpu_timer_target);
    if (!only || strstr(only, "itimer_cpu_time")) run_case("itimer_cpu_time", case_itimer_cpu_time);
    if (!only || strstr(only, "proc_syscall_args")) run_case("proc_syscall_args", case_proc_syscall_args);
    if (!only || strstr(only, "ebpf_checker_refusals")) run_case("ebpf_checker_refusals", case_ebpf_checker_refusals);
    if (!only || strstr(only, "meminfo_busy_cache")) run_case("meminfo_busy_cache", case_meminfo_busy_cache);
    if (!only || strstr(only, "proc_status_mem")) run_case("proc_status_mem", case_proc_status_mem);
    if (!only || strstr(only, "cache_refaults")) run_case("cache_refaults", case_cache_refaults);
    if (!only || strstr(only, "oom_reclaimable")) run_case("oom_reclaimable", case_oom_reclaimable);
    if (!only || strstr(only, "xattr_error_order")) run_case("xattr_error_order", case_xattr_error_order);
    if (!only || strstr(only, "binder_oneway_read")) run_case("binder_oneway_read", case_binder_oneway_read);
    if (!only || strstr(only, "binder_death_read")) run_case("binder_death_read", case_binder_death_read);
    if (!only || strstr(only, "binder_dead_handle")) run_case("binder_dead_handle", case_binder_dead_handle);
    if (!only || strstr(only, "big_io_fragmented")) run_case("big_io_fragmented", case_big_io_fragmented);
    if (!only || strstr(only, "ebpf_program_results")) run_case("ebpf_program_results", case_ebpf_program_results);
    if (!only || strstr(only, "ebpf_atomics")) run_case("ebpf_atomics", case_ebpf_atomics);
    if (!only || strstr(only, "unix_stream_writer_wakes")) run_case("unix_stream_writer_wakes", case_unix_stream_writer_wakes);
    if (!only || strstr(only, "readv_keeps_data")) run_case("readv_keeps_data", case_readv_keeps_data);
    if (!only || strstr(only, "sendfile_short_write")) run_case("sendfile_short_write", case_sendfile_short_write);
    if (!only || strstr(only, "splice_keeps_unsent")) run_case("splice_keeps_unsent", case_splice_keeps_unsent);
    if (!only || strstr(only, "pipe_atomic_write_sleeps")) run_case("pipe_atomic_write_sleeps", case_pipe_atomic_write_sleeps);
    if (!only || strstr(only, "pty_keeps_data")) run_case("pty_keeps_data", case_pty_keeps_data);
    if (!only || strstr(only, "futex_shared_mappings")) run_case("futex_shared_mappings", case_futex_shared_mappings);
    if (!only || strstr(only, "binder_fd_array")) run_case("binder_fd_array", case_binder_fd_array);
    if (!only || strstr(only, "tagged_mm_calls")) run_case("tagged_mm_calls", case_tagged_mm_calls);
    if (!only || strstr(only, "reclaim_keeps_hot")) run_case("reclaim_keeps_hot", case_reclaim_keeps_hot);
    if (!only || strstr(only, "mem_available")) run_case("mem_available", case_mem_available);
    if (!only || strstr(only, "asid_reuse")) run_case("asid_reuse", case_asid_reuse);
    if (!only || strstr(only, "coarse")) run_case("coarse_clock_fresh", case_coarse_clock_fresh);
    if (!only || strstr(only, "keyring")) {
        run_case("keyring_session_inherited_at_fork", case_keyring_session_inherited_at_fork);
        run_case("keyring_systemd_exec_flow", case_keyring_systemd_exec_flow);
        run_case("keyring_join_session_parallel", case_keyring_join_session_parallel);
    }
    printf("RM_DONE fail=%d\n", g_fail);
    return g_fail ? 1 : 0;
}
