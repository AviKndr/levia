#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <net/if.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* ---- Shared syscall numbers on arm64 ---- */
#ifndef __NR_bpf
#define __NR_bpf 280
#endif
#ifndef __NR_open_tree
#define __NR_open_tree 428
#endif
#ifndef __NR_move_mount
#define __NR_move_mount 429
#endif
#ifndef __NR_mount_setattr
#define __NR_mount_setattr 442
#endif
#ifndef __NR_sched_setattr
#define __NR_sched_setattr 274
#endif
#ifndef __NR_sched_getattr
#define __NR_sched_getattr 275
#endif

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int write_str_file(const char *path, const char *s) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) return -errno;
    size_t len = strlen(s);
    ssize_t w = write(fd, s, len);
    int e = errno;
    close(fd);
    return (w == (ssize_t)len) ? 0 : -(e ? e : EIO);
}

static void report_case(const char *name, int pass, const char *detail) {
    printf("ANDROID4EG_CASE %s %s detail=%s\n", name, pass ? "PASS" : "FAIL", detail ? detail : "");
    fflush(stdout);
}

/* =========================================================================
 * Case 1 & 2: BPF LPM_TRIE & BPF_PROG_TYPE_CGROUP_SOCK_ADDR
 * ========================================================================= */
#define BPF_MAP_CREATE       0
#define BPF_MAP_LOOKUP_ELEM  1
#define BPF_MAP_UPDATE_ELEM  2
#define BPF_MAP_DELETE_ELEM  3
#define BPF_PROG_LOAD        5
#define BPF_PROG_ATTACH      8
#define BPF_PROG_DETACH      9

#define BPF_MAP_TYPE_LPM_TRIE 11
#define BPF_F_NO_PREALLOC     1U
#define BPF_ANY               0ULL

#define BPF_PROG_TYPE_CGROUP_SOCK_ADDR 18
#define BPF_CGROUP_INET4_BIND    8
#define BPF_CGROUP_INET4_CONNECT 10
#define BPF_CGROUP_UDP4_SENDMSG  14
#define BPF_CGROUP_UDP4_RECVMSG  19

struct bpf_insn_raw {
    uint8_t code;
    uint8_t dst_reg : 4;
    uint8_t src_reg : 4;
    int16_t off;
    int32_t imm;
};

#define BPF_INSN(c, d, s, o, i) ((struct bpf_insn_raw){ (uint8_t)(c), (uint8_t)((d)&0xf), (uint8_t)((s)&0xf), (int16_t)(o), (int32_t)(i) })

struct lpm_v4_key {
    uint32_t prefixlen;
    uint8_t ip[4];
};

static int sys_bpf_call(int cmd, void *attr, size_t size) {
    return (int)syscall(__NR_bpf, cmd, attr, (unsigned int)size);
}

static int lpm_put(int mfd, uint32_t plen, uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint32_t val) {
    struct lpm_v4_key k = { plen, {a, b, c, d} };
    uint8_t attr[32];
    memset(attr, 0, sizeof(attr));
    uint32_t fd32 = (uint32_t)mfd;
    uint64_t kp = (uint64_t)(uintptr_t)&k;
    uint64_t vp = (uint64_t)(uintptr_t)&val;
    uint64_t fl = BPF_ANY;
    memcpy(attr + 0, &fd32, 4);
    memcpy(attr + 8, &kp, 8);
    memcpy(attr + 16, &vp, 8);
    memcpy(attr + 24, &fl, 8);
    return sys_bpf_call(BPF_MAP_UPDATE_ELEM, attr, sizeof(attr));
}

static int lpm_get(int mfd, uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint32_t *out) {
    struct lpm_v4_key k = { 32, {a, b, c, d} };
    uint8_t attr[32];
    memset(attr, 0, sizeof(attr));
    uint32_t fd32 = (uint32_t)mfd;
    uint64_t kp = (uint64_t)(uintptr_t)&k;
    uint64_t vp = (uint64_t)(uintptr_t)out;
    memcpy(attr + 0, &fd32, 4);
    memcpy(attr + 8, &kp, 8);
    memcpy(attr + 16, &vp, 8);
    return sys_bpf_call(BPF_MAP_LOOKUP_ELEM, attr, sizeof(attr));
}

static int lpm_del(int mfd, uint32_t plen, uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    struct lpm_v4_key k = { plen, {a, b, c, d} };
    uint8_t attr[32];
    memset(attr, 0, sizeof(attr));
    uint32_t fd32 = (uint32_t)mfd;
    uint64_t kp = (uint64_t)(uintptr_t)&k;
    memcpy(attr + 0, &fd32, 4);
    memcpy(attr + 8, &kp, 8);
    return sys_bpf_call(BPF_MAP_DELETE_ELEM, attr, sizeof(attr));
}

static int test_bpf_lpm_trie(void) {
    char det[192];
    uint8_t attr[64];
    memset(attr, 0, sizeof(attr));
    uint32_t mtype = BPF_MAP_TYPE_LPM_TRIE;
    uint32_t ksz = 8, vsz = 4, me = 32, fl = BPF_F_NO_PREALLOC;
    memcpy(attr + 0, &mtype, 4);
    memcpy(attr + 4, &ksz, 4);
    memcpy(attr + 8, &vsz, 4);
    memcpy(attr + 12, &me, 4);
    memcpy(attr + 16, &fl, 4);
    int mfd = sys_bpf_call(BPF_MAP_CREATE, attr, sizeof(attr));
    if (mfd < 0) {
        snprintf(det, sizeof(det), "BPF_MAP_CREATE(LPM_TRIE) errno=%d", errno);
        report_case("bpf_lpm_trie_longest_prefix", 0, det);
        return -1;
    }
    if (lpm_put(mfd, 0, 0, 0, 0, 0, 10) != 0 ||
        lpm_put(mfd, 8, 10, 0, 0, 0, 20) != 0 ||
        lpm_put(mfd, 24, 10, 20, 30, 0, 30) != 0 ||
        lpm_put(mfd, 32, 10, 20, 30, 40, 40) != 0) {
        snprintf(det, sizeof(det), "lpm_put failed errno=%d", errno);
        close(mfd);
        report_case("bpf_lpm_trie_longest_prefix", 0, det);
        return -1;
    }
    uint32_t v32 = 0, v24 = 0, v8 = 0, v0 = 0;
    if (lpm_get(mfd, 10, 20, 30, 40, &v32) != 0 || v32 != 40 ||
        lpm_get(mfd, 10, 20, 30, 99, &v24) != 0 || v24 != 30 ||
        lpm_get(mfd, 10, 99, 1, 2, &v8) != 0 || v8 != 20 ||
        lpm_get(mfd, 192, 168, 1, 5, &v0) != 0 || v0 != 10) {
        snprintf(det, sizeof(det), "lookup mismatch %u/%u/%u/%u", v32, v24, v8, v0);
        close(mfd);
        report_case("bpf_lpm_trie_longest_prefix", 0, det);
        return -1;
    }
    if (lpm_del(mfd, 24, 10, 20, 30, 0) != 0) {
        snprintf(det, sizeof(det), "lpm_del failed errno=%d", errno);
        close(mfd);
        report_case("bpf_lpm_trie_longest_prefix", 0, det);
        return -1;
    }
    uint32_t v24_after = 0, v32_after = 0;
    if (lpm_get(mfd, 10, 20, 30, 99, &v24_after) != 0 || v24_after != 20 ||
        lpm_get(mfd, 10, 20, 30, 40, &v32_after) != 0 || v32_after != 40) {
        snprintf(det, sizeof(det), "after delete mismatch %u/%u", v24_after, v32_after);
        close(mfd);
        report_case("bpf_lpm_trie_longest_prefix", 0, det);
        return -1;
    }
    close(mfd);
    snprintf(det, sizeof(det), "/32=%u /24=%u /8=%u /0=%u del(/24)->%u",
             v32, v24, v8, v0, v24_after);
    report_case("bpf_lpm_trie_longest_prefix", 1, det);
    return 0;
}

static int bpf_load_sock_addr(uint32_t attach_type, const struct bpf_insn_raw *insns, uint32_t count) {
    char logbuf[2048];
    memset(logbuf, 0, sizeof(logbuf));
    const char *lic = "GPL";
    uint8_t attr[144];
    memset(attr, 0, sizeof(attr));
    uint32_t ptype = BPF_PROG_TYPE_CGROUP_SOCK_ADDR;
    uint64_t iptr = (uint64_t)(uintptr_t)insns;
    uint64_t lptr = (uint64_t)(uintptr_t)lic;
    uint32_t log_lvl = 1;
    uint32_t log_sz = sizeof(logbuf);
    uint64_t log_ptr = (uint64_t)(uintptr_t)logbuf;
    memcpy(attr + 0, &ptype, 4);
    memcpy(attr + 4, &count, 4);
    memcpy(attr + 8, &iptr, 8);
    memcpy(attr + 16, &lptr, 8);
    memcpy(attr + 24, &log_lvl, 4);
    memcpy(attr + 28, &log_sz, 4);
    memcpy(attr + 32, &log_ptr, 8);
    memcpy(attr + 68, &attach_type, 4);
    int fd = sys_bpf_call(BPF_PROG_LOAD, attr, sizeof(attr));
    if (fd < 0 && logbuf[0]) {
        fprintf(stderr, "[bpf_load_sock_addr %u] %s\n", attach_type, logbuf);
    }
    return fd;
}

static int bpf_cg_attach_op(int cmd, int cg_fd, int prog_fd, uint32_t attach_type) {
    uint8_t attr[32];
    memset(attr, 0, sizeof(attr));
    uint32_t tf = (uint32_t)cg_fd;
    uint32_t pf = (uint32_t)prog_fd;
    memcpy(attr + 0, &tf, 4);
    memcpy(attr + 4, &pf, 4);
    memcpy(attr + 8, &attach_type, 4);
    return sys_bpf_call(cmd, attr, sizeof(attr));
}

static int test_bpf_cgroup_sock_addr(void) {
    char det[220];
    mkdir("/sys/fs/cgroup", 0755);
    (void)mount("none", "/sys/fs/cgroup", "cgroup2", 0, NULL);
    mkdir("/sys/fs/cgroup/bpf_sa_test", 0755);
    char pids[32];
    snprintf(pids, sizeof(pids), "%d\n", getpid());
    if (write_str_file("/sys/fs/cgroup/bpf_sa_test/cgroup.procs", pids) != 0) {
        report_case("bpf_cgroup_sock_addr_hooks", 0, "cannot move self to cgroup2");
        return -1;
    }
    int cg_fd = open("/sys/fs/cgroup/bpf_sa_test", O_RDONLY | O_DIRECTORY);
    if (cg_fd < 0) {
        write_str_file("/sys/fs/cgroup/cgroup.procs", pids);
        report_case("bpf_cgroup_sock_addr_hooks", 0, "open cgroup dir failed");
        return -1;
    }

    /* Local TCP & UDP servers on 127.0.0.1 */
    int tcp_srv = socket(AF_INET, SOCK_STREAM, 0);
    int udp_srv = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in sin_tcp = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
    struct sockaddr_in sin_udp = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
    socklen_t sl = sizeof(sin_tcp);
    if (tcp_srv < 0 || udp_srv < 0 ||
        bind(tcp_srv, (struct sockaddr *)&sin_tcp, sizeof(sin_tcp)) != 0 || listen(tcp_srv, 4) != 0 ||
        getsockname(tcp_srv, (struct sockaddr *)&sin_tcp, &sl) != 0 ||
        bind(udp_srv, (struct sockaddr *)&sin_udp, sizeof(sin_udp)) != 0 ||
        getsockname(udp_srv, (struct sockaddr *)&sin_udp, &sl) != 0) {
        close(tcp_srv); close(udp_srv); close(cg_fd);
        write_str_file("/sys/fs/cgroup/cgroup.procs", pids);
        report_case("bpf_cgroup_sock_addr_hooks", 0, "local tcp/udp server setup failed");
        return -1;
    }

    uint32_t loop_ip_mem;
    uint32_t tmp_ip = htonl(INADDR_LOOPBACK);
    memcpy(&loop_ip_mem, &tmp_ip, 4); /* host-endian representation of bytes in sockaddr memory */
    uint32_t tcp_port_mem = (uint16_t)sin_tcp.sin_port;
    uint32_t udp_port_mem = (uint16_t)sin_udp.sin_port;

    struct sockaddr_in fake_dst;
    fake_dst.sin_port = htons(9999);
    uint32_t match_tcp_port_mem = (uint16_t)fake_dst.sin_port;

    /* 1. INET4_CONNECT rewrite: if *(u16*)(r1+24) == htons(9999) rewrite ip=127.0.0.1, port=tcp_port */
    struct bpf_insn_raw conn_insns[] = {
        BPF_INSN(0x69, 2, 1, 24, 0), /* r2 = *(u16*)(r1+24) */
        BPF_INSN(0x55, 2, 0, 2, (int32_t)match_tcp_port_mem), /* if r2 != match goto +2 (allow) */
        BPF_INSN(0x62, 1, 0, 4, (int32_t)loop_ip_mem),       /* *(u32*)(r1+4) = 127.0.0.1 */
        BPF_INSN(0x62, 1, 0, 24, (int32_t)tcp_port_mem),     /* *(u32*)(r1+24) = tcp_port */
        BPF_INSN(0xb7, 0, 0, 0, 1),                          /* r0 = 1 */
        BPF_INSN(0x95, 0, 0, 0, 0),                          /* exit */
    };
    int p_conn = bpf_load_sock_addr(BPF_CGROUP_INET4_CONNECT, conn_insns, 6);

    /* 2. INET4_BIND deny port 17777 */
    uint32_t deny_bind_mem = htons(17777);
    struct bpf_insn_raw bind_insns[] = {
        BPF_INSN(0x69, 2, 1, 24, 0),
        BPF_INSN(0x55, 2, 0, 2, (int32_t)deny_bind_mem), /* if != 17777 allow */
        BPF_INSN(0xb7, 0, 0, 0, 0),                      /* r0 = 0 (deny -> EPERM) */
        BPF_INSN(0x95, 0, 0, 0, 0),
        BPF_INSN(0xb7, 0, 0, 0, 1),
        BPF_INSN(0x95, 0, 0, 0, 0),
    };
    int p_bind = bpf_load_sock_addr(BPF_CGROUP_INET4_BIND, bind_insns, 6);

    /* 3. UDP4_SENDMSG rewrite htons(8888) -> 127.0.0.1:udp_port */
    uint32_t match_udp_mem = htons(8888);
    struct bpf_insn_raw send_insns[] = {
        BPF_INSN(0x69, 2, 1, 24, 0),
        BPF_INSN(0x55, 2, 0, 2, (int32_t)match_udp_mem),
        BPF_INSN(0x62, 1, 0, 4, (int32_t)loop_ip_mem),
        BPF_INSN(0x62, 1, 0, 24, (int32_t)udp_port_mem),
        BPF_INSN(0xb7, 0, 0, 0, 1),
        BPF_INSN(0x95, 0, 0, 0, 0),
    };
    int p_send = bpf_load_sock_addr(BPF_CGROUP_UDP4_SENDMSG, send_insns, 6);

    /* 4. UDP4_RECVMSG rewrite source ip=203.0.113.7 port=5555 when coming from udp_srv */
    uint32_t spoof_ip_mem;
    uint32_t sip = inet_addr("203.0.113.7");
    memcpy(&spoof_ip_mem, &sip, 4);
    uint32_t spoof_port_mem = htons(5555);
    struct bpf_insn_raw recv_insns[] = {
        BPF_INSN(0x69, 2, 1, 24, 0),
        BPF_INSN(0x55, 2, 0, 2, (int32_t)udp_port_mem),
        BPF_INSN(0x62, 1, 0, 4, (int32_t)spoof_ip_mem),
        BPF_INSN(0x62, 1, 0, 24, (int32_t)spoof_port_mem),
        BPF_INSN(0xb7, 0, 0, 0, 1),
        BPF_INSN(0x95, 0, 0, 0, 0),
    };
    int p_recv = bpf_load_sock_addr(BPF_CGROUP_UDP4_RECVMSG, recv_insns, 6);

    if (p_conn < 0 || p_bind < 0 || p_send < 0 || p_recv < 0) {
        snprintf(det, sizeof(det), "load failed c=%d b=%d s=%d r=%d errno=%d",
                 p_conn, p_bind, p_send, p_recv, errno);
        goto fail_cleanup;
    }
    if (bpf_cg_attach_op(BPF_PROG_ATTACH, cg_fd, p_conn, BPF_CGROUP_INET4_CONNECT) != 0 ||
        bpf_cg_attach_op(BPF_PROG_ATTACH, cg_fd, p_bind, BPF_CGROUP_INET4_BIND) != 0 ||
        bpf_cg_attach_op(BPF_PROG_ATTACH, cg_fd, p_send, BPF_CGROUP_UDP4_SENDMSG) != 0 ||
        bpf_cg_attach_op(BPF_PROG_ATTACH, cg_fd, p_recv, BPF_CGROUP_UDP4_RECVMSG) != 0) {
        snprintf(det, sizeof(det), "attach failed errno=%d", errno);
        goto fail_cleanup;
    }

    /* Test CONNECT redirect */
    int tc = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in dst = { .sin_family = AF_INET, .sin_port = htons(9999) };
    dst.sin_addr.s_addr = inet_addr("198.51.100.42");
    if (connect(tc, (struct sockaddr *)&dst, sizeof(dst)) != 0) {
        close(tc);
        snprintf(det, sizeof(det), "connect redirect errno=%d", errno);
        goto fail_cleanup;
    }
    int ta = accept(tcp_srv, NULL, NULL);
    struct sockaddr_in peer; socklen_t pl = sizeof(peer);
    if (ta < 0 || getpeername(tc, (struct sockaddr *)&peer, &pl) != 0 ||
        peer.sin_addr.s_addr != htonl(INADDR_LOOPBACK) || peer.sin_port != sin_tcp.sin_port) {
        close(tc); if (ta >= 0) close(ta);
        snprintf(det, sizeof(det), "connect peer mismatch");
        goto fail_cleanup;
    }
    char cbuf[8] = {0};
    (void)write(tc, "PING", 4);
    if (read(ta, cbuf, 4) != 4 || memcmp(cbuf, "PING", 4) != 0) {
        close(tc); close(ta);
        snprintf(det, sizeof(det), "tcp data mismatch");
        goto fail_cleanup;
    }
    close(tc); close(ta);

    /* Test BIND deny then detach->allow */
    int bs = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in baddr = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = htons(17777) };
    if (bind(bs, (struct sockaddr *)&baddr, sizeof(baddr)) == 0 || errno != EPERM) {
        close(bs);
        snprintf(det, sizeof(det), "expected bind deny EPERM, got errno=%d", errno);
        goto fail_cleanup;
    }
    (void)bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_bind, BPF_CGROUP_INET4_BIND);
    if (bind(bs, (struct sockaddr *)&baddr, sizeof(baddr)) != 0) {
        close(bs);
        snprintf(det, sizeof(det), "bind after detach failed errno=%d", errno);
        goto fail_cleanup;
    }
    close(bs);

    /* Test UDP SENDMSG rewrite + RECVMSG rewrite */
    int uc = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in ubind = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
    if (bind(uc, (struct sockaddr *)&ubind, sizeof(ubind)) != 0) {
        close(uc);
        snprintf(det, sizeof(det), "uc bind failed");
        goto fail_cleanup;
    }
    struct sockaddr_in udst = { .sin_family = AF_INET, .sin_port = htons(8888) };
    udst.sin_addr.s_addr = inet_addr("198.51.100.43");
    if (sendto(uc, "U4", 2, 0, (struct sockaddr *)&udst, sizeof(udst)) != 2) {
        close(uc);
        snprintf(det, sizeof(det), "udp sendto redirect failed errno=%d", errno);
        goto fail_cleanup;
    }
    char ubuf[16]; struct sockaddr_in ufrom; socklen_t ufl = sizeof(ufrom);
    if (recvfrom(udp_srv, ubuf, sizeof(ubuf), 0, (struct sockaddr *)&ufrom, &ufl) != 2) {
        close(uc);
        snprintf(det, sizeof(det), "udp_srv recvfrom failed errno=%d", errno);
        goto fail_cleanup;
    }
    if (sendto(udp_srv, "OK", 2, 0, (struct sockaddr *)&ufrom, ufl) != 2) {
        close(uc);
        snprintf(det, sizeof(det), "udp_srv reply failed");
        goto fail_cleanup;
    }
    struct sockaddr_in cfrom; socklen_t cfl = sizeof(cfrom);
    if (recvfrom(uc, ubuf, sizeof(ubuf), 0, (struct sockaddr *)&cfrom, &cfl) != 2 ||
        cfrom.sin_addr.s_addr != inet_addr("203.0.113.7") || cfrom.sin_port != htons(5555)) {
        close(uc);
        snprintf(det, sizeof(det), "recvmsg rewrite mismatch port=%u", ntohs(cfrom.sin_port));
        goto fail_cleanup;
    }
    close(uc);

    (void)bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_conn, BPF_CGROUP_INET4_CONNECT);
    (void)bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_send, BPF_CGROUP_UDP4_SENDMSG);
    (void)bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_recv, BPF_CGROUP_UDP4_RECVMSG);
    close(p_conn); close(p_bind); close(p_send); close(p_recv);
    close(tcp_srv); close(udp_srv); close(cg_fd);
    write_str_file("/sys/fs/cgroup/cgroup.procs", pids);
    report_case("bpf_cgroup_sock_addr_hooks", 1,
                "INET4_CONNECT rewrite+BIND deny/allow+UDP4_SENDMSG/RECVMSG rewrite");
    return 0;

fail_cleanup:
    if (p_conn >= 0) { bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_conn, BPF_CGROUP_INET4_CONNECT); close(p_conn); }
    if (p_bind >= 0) { bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_bind, BPF_CGROUP_INET4_BIND); close(p_bind); }
    if (p_send >= 0) { bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_send, BPF_CGROUP_UDP4_SENDMSG); close(p_send); }
    if (p_recv >= 0) { bpf_cg_attach_op(BPF_PROG_DETACH, cg_fd, p_recv, BPF_CGROUP_UDP4_RECVMSG); close(p_recv); }
    close(tcp_srv); close(udp_srv); close(cg_fd);
    write_str_file("/sys/fs/cgroup/cgroup.procs", pids);
    report_case("bpf_cgroup_sock_addr_hooks", 0, det);
    return -1;
}

/* =========================================================================
 * Case 3: fwmark + UID_RANGE Policy Routing Across Multiple FIB Tables
 * ========================================================================= */
#define TUNSETIFF   0x400454caUL
#define IFF_TUN     0x0001
#define IFF_NO_PI   0x1000

struct nl_hdr {
    uint32_t nlmsg_len;
    uint16_t nlmsg_type;
    uint16_t nlmsg_flags;
    uint32_t nlmsg_seq;
    uint32_t nlmsg_pid;
};
struct nl_attr {
    uint16_t nla_len;
    uint16_t nla_type;
};
struct nl_rtmsg {
    uint8_t rtm_family;
    uint8_t rtm_dst_len;
    uint8_t rtm_src_len;
    uint8_t rtm_tos;
    uint8_t rtm_table;
    uint8_t rtm_protocol;
    uint8_t rtm_scope;
    uint8_t rtm_type;
    uint32_t rtm_flags;
};
struct nl_fib_rule_hdr {
    uint8_t family;
    uint8_t dst_len;
    uint8_t src_len;
    uint8_t tos;
    uint8_t table;
    uint8_t res1;
    uint8_t res2;
    uint8_t action;
    uint32_t flags;
};

static size_t nl_add_attr(uint8_t *buf, size_t off, uint16_t type, const void *data, size_t len) {
    struct nl_attr *a = (struct nl_attr *)(buf + off);
    a->nla_len = (uint16_t)(4 + len);
    a->nla_type = type;
    if (len) memcpy(buf + off + 4, data, len);
    return off + ((4 + len + 3) & ~3UL);
}

static int nl_talk(int nl, void *req, size_t req_len, uint8_t *rep, size_t rep_cap, int *out_oif) {
    struct nl_hdr *h = (struct nl_hdr *)req;
    h->nlmsg_len = (uint32_t)req_len;
    if (send(nl, req, req_len, 0) != (ssize_t)req_len) return -errno;
    ssize_t n = recv(nl, rep, rep_cap, 0);
    if (n < 16) return -EIO;
    if (out_oif) *out_oif = 0;
    size_t pos = 0;
    while (pos + 16 <= (size_t)n) {
        struct nl_hdr *rh = (struct nl_hdr *)(rep + pos);
        if (rh->nlmsg_len < 16 || pos + rh->nlmsg_len > (size_t)n) break;
        if (rh->nlmsg_type == 2 /* NLMSG_ERROR */ && rh->nlmsg_len >= 20) {
            int32_t err = 0;
            memcpy(&err, rep + pos + 16, 4);
            return err;
        }
        if (rh->nlmsg_type == 24 /* RTM_NEWROUTE */ && out_oif && rh->nlmsg_len >= 16 + sizeof(struct nl_rtmsg)) {
            size_t aoff = pos + 16 + sizeof(struct nl_rtmsg);
            size_t end = pos + rh->nlmsg_len;
            while (aoff + 4 <= end) {
                struct nl_attr na;
                memcpy(&na, rep + aoff, 4);
                if (na.nla_len < 4 || aoff + na.nla_len > end) break;
                if (na.nla_type == 4 /* RTA_OIF */ && na.nla_len >= 8) {
                    memcpy(out_oif, rep + aoff + 4, 4);
                }
                aoff += (na.nla_len + 3) & ~3U;
            }
        }
        if (rh->nlmsg_type == 3 /* NLMSG_DONE */) break;
        pos += (rh->nlmsg_len + 3) & ~3U;
    }
    return 0;
}

static int open_tun_with_ip(const char *name, const char *ip_str, int *out_ifindex) {
    int fd = open("/dev/net/tun", O_RDWR);
    if (fd < 0) return -1;
    struct ifreq ifr;
    memset(&ifr, 0, sizeof(ifr));
    snprintf(ifr.ifr_name, sizeof(ifr.ifr_name), "%s", name);
    ifr.ifr_flags = IFF_TUN | IFF_NO_PI;
    if (ioctl(fd, TUNSETIFF, &ifr) != 0) { close(fd); return -1; }

    int ctl = socket(AF_INET, SOCK_DGRAM, 0);
    if (ctl < 0) { close(fd); return -1; }
    memset(&ifr, 0, sizeof(ifr));
    snprintf(ifr.ifr_name, sizeof(ifr.ifr_name), "%s", name);
    if (ioctl(ctl, SIOCGIFINDEX, &ifr) != 0) { close(ctl); close(fd); return -1; }
    *out_ifindex = ifr.ifr_ifindex;

    struct sockaddr_in sa = { .sin_family = AF_INET };
    sa.sin_addr.s_addr = inet_addr(ip_str);
    memcpy(&ifr.ifr_addr, &sa, sizeof(sa));
    if (ioctl(ctl, SIOCSIFADDR, &ifr) != 0) { close(ctl); close(fd); return -1; }

    sa.sin_addr.s_addr = inet_addr("255.255.255.0");
    memcpy(&ifr.ifr_netmask, &sa, sizeof(sa));
    (void)ioctl(ctl, SIOCSIFNETMASK, &ifr);

    if (ioctl(ctl, SIOCGIFFLAGS, &ifr) != 0) { close(ctl); close(fd); return -1; }
    ifr.ifr_flags |= IFF_UP | IFF_RUNNING;
    if (ioctl(ctl, SIOCSIFFLAGS, &ifr) != 0) { close(ctl); close(fd); return -1; }
    close(ctl);
    return fd;
}

static int nl_add_route_table(int nl, uint32_t seq, uint32_t table, uint32_t oif) {
    uint8_t buf[256], rep[512];
    memset(buf, 0, sizeof(buf));
    struct nl_hdr *h = (struct nl_hdr *)buf;
    h->nlmsg_type = 24; /* RTM_NEWROUTE */
    h->nlmsg_flags = 1 | 4 | 0x400; /* REQUEST|ACK|CREATE */
    h->nlmsg_seq = seq;
    struct nl_rtmsg *r = (struct nl_rtmsg *)(buf + 16);
    r->rtm_family = AF_INET;
    r->rtm_table = (table < 256) ? (uint8_t)table : 252;
    r->rtm_protocol = 4; /* STATIC */
    r->rtm_scope = 253;  /* LINK */
    r->rtm_type = 1;     /* UNICAST */
    size_t off = 16 + sizeof(*r);
    off = nl_add_attr(buf, off, 15 /* RTA_TABLE */, &table, 4);
    off = nl_add_attr(buf, off, 4 /* RTA_OIF */, &oif, 4);
    return nl_talk(nl, buf, off, rep, sizeof(rep), NULL);
}

static int nl_rule_op(int nl, uint16_t type, uint32_t seq, uint32_t prio, uint32_t table,
                      uint32_t fwmark, uint32_t fwmask, int has_uid, uint32_t u0, uint32_t u1) {
    uint8_t buf[256], rep[512];
    memset(buf, 0, sizeof(buf));
    struct nl_hdr *h = (struct nl_hdr *)buf;
    h->nlmsg_type = type; /* RTM_NEWRULE=32, RTM_DELRULE=33 */
    h->nlmsg_flags = 1 | 4 | (type == 32 ? 0x600 : 0);
    h->nlmsg_seq = seq;
    struct nl_fib_rule_hdr *fr = (struct nl_fib_rule_hdr *)(buf + 16);
    fr->family = AF_INET;
    fr->table = (table < 256) ? (uint8_t)table : 252;
    fr->action = 1; /* FR_ACT_TO_TBL */
    size_t off = 16 + sizeof(*fr);
    off = nl_add_attr(buf, off, 6 /* FRA_PRIORITY */, &prio, 4);
    off = nl_add_attr(buf, off, 15 /* FRA_TABLE */, &table, 4);
    if (fwmask != 0) {
        off = nl_add_attr(buf, off, 10 /* FRA_FWMARK */, &fwmark, 4);
        off = nl_add_attr(buf, off, 16 /* FRA_FWMASK */, &fwmask, 4);
    }
    if (has_uid) {
        uint32_t ur[2] = { u0, u1 };
        off = nl_add_attr(buf, off, 20 /* FRA_UID_RANGE */, ur, 8);
    }
    return nl_talk(nl, buf, off, rep, sizeof(rep), NULL);
}

static int nl_getroute_oif(int nl, uint32_t seq, uint32_t dst_be, uint32_t mark, uint32_t uid, int *oif) {
    uint8_t buf[256], rep[1024];
    memset(buf, 0, sizeof(buf));
    struct nl_hdr *h = (struct nl_hdr *)buf;
    h->nlmsg_type = 26; /* RTM_GETROUTE */
    h->nlmsg_flags = 1; /* REQUEST */
    h->nlmsg_seq = seq;
    struct nl_rtmsg *r = (struct nl_rtmsg *)(buf + 16);
    r->rtm_family = AF_INET;
    r->rtm_dst_len = 32;
    size_t off = 16 + sizeof(*r);
    off = nl_add_attr(buf, off, 1 /* RTA_DST */, &dst_be, 4);
    if (mark != 0) off = nl_add_attr(buf, off, 16 /* RTA_MARK */, &mark, 4);
    if (uid != 0) off = nl_add_attr(buf, off, 25 /* RTA_UID */, &uid, 4);
    return nl_talk(nl, buf, off, rep, sizeof(rep), oif);
}

static int test_fwmark_policy_routing(void) {
    char det[220];
    int idx0 = 0, idx1 = 0;
    int tfd0 = open_tun_with_ip("p4tun0", "10.111.0.1", &idx0);
    int tfd1 = open_tun_with_ip("p4tun1", "10.222.0.1", &idx1);
    int nl = socket(AF_NETLINK, SOCK_RAW, 0 /* NETLINK_ROUTE */);
    if (tfd0 < 0 || tfd1 < 0 || nl < 0) {
        if (tfd0 >= 0) close(tfd0);
        if (tfd1 >= 0) close(tfd1);
        if (nl >= 0) close(nl);
        report_case("fwmark_and_uid_policy_routing", 0, "tun/netlink setup failed");
        return -1;
    }

    int rc = 0;
    rc |= nl_add_route_table(nl, 1, 100, (uint32_t)idx0);
    rc |= nl_add_route_table(nl, 2, 200, (uint32_t)idx1);
    rc |= nl_rule_op(nl, 32, 3, 1000, 100, 0x100, 0xfff, 0, 0, 0);
    rc |= nl_rule_op(nl, 32, 4, 1001, 200, 0x200, 0xfff, 0, 0, 0);
    rc |= nl_rule_op(nl, 32, 5, 1002, 200, 0, 0, 1, 5000, 5099);
    if (rc != 0) {
        snprintf(det, sizeof(det), "netlink route/rule add failed rc=%d", rc);
        goto fail;
    }

    /* Verify RTM_GETRULE dump sees >= 3 custom entries (incl UID_RANGE prio 1002) */
    uint8_t greq[64], grep[4096];
    memset(greq, 0, sizeof(greq));
    struct nl_hdr *gh = (struct nl_hdr *)greq;
    gh->nlmsg_len = 16 + sizeof(struct nl_fib_rule_hdr);
    gh->nlmsg_type = 34; /* RTM_GETRULE */
    gh->nlmsg_flags = 1 | 0x300; /* NLM_F_REQUEST | NLM_F_DUMP */
    gh->nlmsg_seq = 6;
    ((struct nl_fib_rule_hdr *)(greq + 16))->family = AF_INET;
    send(nl, greq, gh->nlmsg_len, 0);
    int seen_100 = 0, seen_200 = 0, seen_uid = 0, dump_done = 0;
    for (int dmsg = 0; dmsg < 64 && !dump_done; dmsg++) {
        struct pollfd dpfd = { nl, POLLIN, 0 };
        if (poll(&dpfd, 1, 200) <= 0) break;
        ssize_t grn = recv(nl, grep, sizeof(grep), 0);
        if (grn <= 0) break;
        size_t pos = 0;
        while (pos + 16 <= (size_t)grn) {
            struct nl_hdr *rh = (struct nl_hdr *)(grep + pos);
            if (rh->nlmsg_len < 16 || pos + rh->nlmsg_len > (size_t)grn) break;
            if (rh->nlmsg_type == 3 /* NLMSG_DONE */) {
                dump_done = 1;
                break;
            }
            if (rh->nlmsg_type == 32 && rh->nlmsg_len >= 16 + sizeof(struct nl_fib_rule_hdr)) {
                struct nl_fib_rule_hdr *fr = (struct nl_fib_rule_hdr *)(grep + pos + 16);
                if (fr->table == 100) seen_100 = 1;
                if (fr->table == 200) seen_200 = 1;
                size_t ao = pos + 16 + sizeof(*fr);
                size_t end = pos + rh->nlmsg_len;
                while (ao + 4 <= end) {
                    struct nl_attr na; memcpy(&na, grep + ao, 4);
                    if (na.nla_len < 4 || ao + na.nla_len > end) break;
                    if (na.nla_type == 20) seen_uid = 1;
                    ao += (na.nla_len + 3) & ~3U;
                }
            }
            pos += (rh->nlmsg_len + 3) & ~3U;
        }
    }

    int oif_m1 = 0, oif_m2 = 0, oif_u = 0;
    uint32_t probe_dst = inet_addr("198.51.100.77");
    if (nl_getroute_oif(nl, 7, probe_dst, 0x100, 0, &oif_m1) != 0 ||
        nl_getroute_oif(nl, 8, probe_dst, 0x200, 0, &oif_m2) != 0 ||
        nl_getroute_oif(nl, 9, probe_dst, 0, 5050, &oif_u) != 0 ||
        oif_m1 != idx0 || oif_m2 != idx1 || oif_u != idx1 || !seen_100 || !seen_200 || !seen_uid) {
        snprintf(det, sizeof(det), "lookup/dump mismatch oif=%d/%d/%d idx=%d/%d seen=%d/%d/%d",
                 oif_m1, oif_m2, oif_u, idx0, idx1, seen_100, seen_200, seen_uid);
        goto fail;
    }

    /* Send real SO_MARK=0x100 and SO_MARK=0x200 UDP datagrams & read off tun0 vs tun1 */
    int s1 = socket(AF_INET, SOCK_DGRAM, 0);
    int s2 = socket(AF_INET, SOCK_DGRAM, 0);
    uint32_t mk1 = 0x100, mk2 = 0x200;
    setsockopt(s1, SOL_SOCKET, SO_MARK, &mk1, sizeof(mk1));
    setsockopt(s2, SOL_SOCKET, SO_MARK, &mk2, sizeof(mk2));
    struct sockaddr_in dst = { .sin_family = AF_INET, .sin_port = htons(4444) };
    dst.sin_addr.s_addr = probe_dst;
    (void)sendto(s1, "MARK100", 7, 0, (struct sockaddr *)&dst, sizeof(dst));
    (void)sendto(s2, "MARK200", 7, 0, (struct sockaddr *)&dst, sizeof(dst));
    close(s1); close(s2);

    int got_v4_0 = 0, got_v4_1 = 0, wrong = 0;
    ssize_t v4_len0 = 0, v4_len1 = 0;
    for (int iter = 0; iter < 16 && (!got_v4_0 || !got_v4_1); iter++) {
        struct pollfd pfds[2] = { { tfd0, POLLIN, 0 }, { tfd1, POLLIN, 0 } };
        if (poll(pfds, 2, 200) <= 0) break;
        if (pfds[0].revents & POLLIN) {
            uint8_t pkt[256];
            ssize_t n = read(tfd0, pkt, sizeof(pkt));
            if (n >= 28 && (pkt[0] >> 4) == 4) {
                if (memmem(pkt, (size_t)n, "MARK100", 7)) { got_v4_0 = 1; v4_len0 = n; }
                if (memmem(pkt, (size_t)n, "MARK200", 7)) wrong = 1;
            }
        }
        if (pfds[1].revents & POLLIN) {
            uint8_t pkt[256];
            ssize_t n = read(tfd1, pkt, sizeof(pkt));
            if (n >= 28 && (pkt[0] >> 4) == 4) {
                if (memmem(pkt, (size_t)n, "MARK200", 7)) { got_v4_1 = 1; v4_len1 = n; }
                if (memmem(pkt, (size_t)n, "MARK100", 7)) wrong = 1;
            }
        }
    }
    if (!got_v4_0 || !got_v4_1 || wrong) {
        snprintf(det, sizeof(det), "packet steer mismatch v4_0=%d(%zd) v4_1=%d(%zd) wrong=%d",
                 got_v4_0, v4_len0, got_v4_1, v4_len1, wrong);
        goto fail;
    }

    nl_rule_op(nl, 33, 10, 1000, 100, 0x100, 0xfff, 0, 0, 0);
    nl_rule_op(nl, 33, 11, 1001, 200, 0x200, 0xfff, 0, 0, 0);
    nl_rule_op(nl, 33, 12, 1002, 200, 0, 0, 1, 5000, 5099);
    close(tfd0); close(tfd1); close(nl);
    snprintf(det, sizeof(det), "tun0(t100,m=0x100)->%zdB tun1(t200,m=0x200,uid=5050)->%zdB", v4_len0, v4_len1);
    report_case("fwmark_and_uid_policy_routing", 1, det);
    return 0;

fail:
    nl_rule_op(nl, 33, 10, 1000, 100, 0x100, 0xfff, 0, 0, 0);
    nl_rule_op(nl, 33, 11, 1001, 200, 0x200, 0xfff, 0, 0, 0);
    nl_rule_op(nl, 33, 12, 1002, 200, 0, 0, 1, 5000, 5099);
    close(tfd0); close(tfd1); close(nl);
    report_case("fwmark_and_uid_policy_routing", 0, det);
    return -1;
}

/* =========================================================================
 * Case 4: FUSE Passthrough Zero-Roundtrip
 * ========================================================================= */
#define FUSE_DEV_IOC_BACKING_OPEN  0x4010e501UL
#define FUSE_DEV_IOC_BACKING_CLOSE 0x4004e502UL
#define FUSE_PASSTHROUGH_BIT       (1U << 5)
#define FOPEN_PASSTHROUGH_FLAG     (1U << 7)

#define FUSE_OP_LOOKUP  1
#define FUSE_OP_GETATTR 3
#define FUSE_OP_OPEN    14
#define FUSE_OP_READ    15
#define FUSE_OP_WRITE   16
#define FUSE_OP_RELEASE 18
#define FUSE_OP_FSYNC   20
#define FUSE_OP_FLUSH   25
#define FUSE_OP_INIT    26
#define FUSE_OP_DESTROY 38

struct fuse_backing_map_req {
    int32_t fd;
    uint32_t flags;
    uint64_t padding;
};

struct fuse_pt_ctx {
    int fuse_fd;
    int backing_fd;
    int backing_id;
    atomic_int stop;
    atomic_int init_ok;
    atomic_int init_kernel_has_pt;
    atomic_int pt_reads;
    atomic_int pt_writes;
    atomic_int norm_reads;
    atomic_int norm_writes;
    uint8_t norm_buf[8192];
    size_t norm_sz;
};

static void fill_fuse_attr(uint8_t *a, uint64_t ino, uint64_t sz, uint32_t mode) {
    memset(a, 0, 88);
    uint64_t blk = (sz + 4095) / 4096;
    uint32_t nlink = (mode & S_IFDIR) ? 2 : 1;
    uint32_t bsz = 4096;
    memcpy(a + 0, &ino, 8);
    memcpy(a + 8, &sz, 8);
    memcpy(a + 16, &blk, 8);
    memcpy(a + 60, &mode, 4);
    memcpy(a + 64, &nlink, 4);
    memcpy(a + 80, &bsz, 4);
}

static void fuse_reply(int fd, uint64_t unique, int32_t err, const void *pay, size_t plen) {
    uint8_t buf[16 + 16384];
    uint32_t total = (uint32_t)(16 + plen);
    memcpy(buf + 0, &total, 4);
    memcpy(buf + 4, &err, 4);
    memcpy(buf + 8, &unique, 8);
    if (plen) memcpy(buf + 16, pay, plen);
    (void)write(fd, buf, total);
}

static void *fuse_pt_daemon(void *arg) {
    struct fuse_pt_ctx *c = (struct fuse_pt_ctx *)arg;
    uint8_t req[16384];
    while (!atomic_load(&c->stop)) {
        struct pollfd pfd = { c->fuse_fd, POLLIN, 0 };
        int pr = poll(&pfd, 1, 50);
        if (pr <= 0) continue;
        ssize_t n = read(c->fuse_fd, req, sizeof(req));
        if (n < 40) continue;
        uint32_t opcode = 0;
        uint64_t unique = 0, nodeid = 0;
        memcpy(&opcode, req + 4, 4);
        memcpy(&unique, req + 8, 8);
        memcpy(&nodeid, req + 16, 8);

        if (opcode == FUSE_OP_INIT) {
            uint32_t flags2 = 0;
            if (n >= 60) memcpy(&flags2, req + 56, 4);
            atomic_store(&c->init_kernel_has_pt, (flags2 & FUSE_PASSTHROUGH_BIT) ? 1 : 0);
            struct fuse_backing_map_req bm = { c->backing_fd, 0, 0 };
            c->backing_id = ioctl(c->fuse_fd, FUSE_DEV_IOC_BACKING_OPEN, &bm);
            uint8_t rep[64];
            memset(rep, 0, sizeof(rep));
            uint32_t maj = 7, min = 40, ra = 131072, mw = 65536, f2 = FUSE_PASSTHROUGH_BIT, msd = 2;
            memcpy(rep + 0, &maj, 4);
            memcpy(rep + 4, &min, 4);
            memcpy(rep + 8, &ra, 4);
            memcpy(rep + 20, &mw, 4);
            memcpy(rep + 32, &f2, 4);
            memcpy(rep + 36, &msd, 4);
            fuse_reply(c->fuse_fd, unique, 0, rep, sizeof(rep));
            atomic_store(&c->init_ok, 1);
        } else if (opcode == FUSE_OP_LOOKUP) {
            const char *nm = (const char *)(req + 40);
            uint8_t eout[128];
            memset(eout, 0, sizeof(eout));
            if (strcmp(nm, "pt_file") == 0) {
                uint64_t nid = 2, ttl = 1;
                memcpy(eout + 0, &nid, 8);
                memcpy(eout + 16, &ttl, 8);
                fill_fuse_attr(eout + 40, 2, 4096, S_IFREG | 0644);
                fuse_reply(c->fuse_fd, unique, 0, eout, sizeof(eout));
            } else if (strcmp(nm, "norm_file") == 0) {
                uint64_t nid = 3, ttl = 1;
                memcpy(eout + 0, &nid, 8);
                memcpy(eout + 16, &ttl, 8);
                fill_fuse_attr(eout + 40, 3, c->norm_sz, S_IFREG | 0644);
                fuse_reply(c->fuse_fd, unique, 0, eout, sizeof(eout));
            } else {
                fuse_reply(c->fuse_fd, unique, -ENOENT, NULL, 0);
            }
        } else if (opcode == FUSE_OP_GETATTR) {
            uint8_t aout[104];
            memset(aout, 0, sizeof(aout));
            if (nodeid == 1) fill_fuse_attr(aout + 16, 1, 0, S_IFDIR | 0755);
            else if (nodeid == 2) fill_fuse_attr(aout + 16, 2, 4096, S_IFREG | 0644);
            else fill_fuse_attr(aout + 16, nodeid, c->norm_sz, S_IFREG | 0644);
            fuse_reply(c->fuse_fd, unique, 0, aout, sizeof(aout));
        } else if (opcode == FUSE_OP_OPEN) {
            uint8_t oout[16];
            memset(oout, 0, sizeof(oout));
            uint64_t fh = nodeid * 100;
            memcpy(oout + 0, &fh, 8);
            if (nodeid == 2 && c->backing_id > 0) {
                uint32_t ofl = FOPEN_PASSTHROUGH_FLAG;
                int32_t bid = c->backing_id;
                memcpy(oout + 8, &ofl, 4);
                memcpy(oout + 12, &bid, 4);
            }
            fuse_reply(c->fuse_fd, unique, 0, oout, sizeof(oout));
        } else if (opcode == FUSE_OP_READ) {
            if (nodeid == 2) atomic_fetch_add(&c->pt_reads, 1);
            else atomic_fetch_add(&c->norm_reads, 1);
            uint64_t off = 0; uint32_t sz = 0;
            memcpy(&off, req + 48, 8);
            memcpy(&sz, req + 56, 4);
            if (off >= c->norm_sz) sz = 0;
            else if (off + sz > c->norm_sz) sz = (uint32_t)(c->norm_sz - off);
            fuse_reply(c->fuse_fd, unique, 0, c->norm_buf + off, sz);
        } else if (opcode == FUSE_OP_WRITE) {
            if (nodeid == 2) atomic_fetch_add(&c->pt_writes, 1);
            else atomic_fetch_add(&c->norm_writes, 1);
            uint64_t off = 0; uint32_t sz = 0;
            memcpy(&off, req + 48, 8);
            memcpy(&sz, req + 56, 4);
            if (off + sz <= sizeof(c->norm_buf) && n >= (ssize_t)(80 + sz)) {
                memcpy(c->norm_buf + off, req + 80, sz);
                if (off + sz > c->norm_sz) c->norm_sz = off + sz;
            }
            uint8_t wout[8]; memset(wout, 0, sizeof(wout));
            memcpy(wout, &sz, 4);
            fuse_reply(c->fuse_fd, unique, 0, wout, sizeof(wout));
        } else {
            fuse_reply(c->fuse_fd, unique, 0, NULL, 0);
        }
    }
    return NULL;
}

static int run_fuse_passthrough_test(const char *case_name, int ops_per_dir) {
    char det[220];
    const char *bpath = "/tmp/fuse_pt_back";
    const char *mpath = "/tmp/fuse_pt_mnt";
    int bfd = open(bpath, O_RDWR | O_CREAT | O_TRUNC, 0644);
    if (bfd < 0) {
        report_case(case_name, 0, "open backing file failed");
        return -1;
    }
    char init_pat[4096];
    memset(init_pat, 'A', sizeof(init_pat));
    (void)write(bfd, init_pat, sizeof(init_pat));

    int ffd = open("/dev/fuse", O_RDWR);
    if (ffd < 0) {
        close(bfd);
        report_case(case_name, 0, "open /dev/fuse failed");
        return -1;
    }
    struct fuse_pt_ctx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.fuse_fd = ffd;
    ctx.backing_fd = bfd;
    ctx.norm_sz = 1024;
    memset(ctx.norm_buf, 'N', 1024);

    pthread_t th;
    pthread_create(&th, NULL, fuse_pt_daemon, &ctx);

    mkdir(mpath, 0755);
    char opts[128];
    snprintf(opts, sizeof(opts), "fd=%d,rootmode=40000,user_id=0,group_id=0", ffd);
    if (mount("fusept", mpath, "fuse", 0, opts) != 0) {
        atomic_store(&ctx.stop, 1);
        pthread_join(th, NULL);
        close(ffd); close(bfd);
        snprintf(det, sizeof(det), "mount fuse failed errno=%d", errno);
        report_case(case_name, 0, det);
        return -1;
    }

    char p_pt[96], p_norm[96];
    snprintf(p_pt, sizeof(p_pt), "%s/pt_file", mpath);
    snprintf(p_norm, sizeof(p_norm), "%s/norm_file", mpath);

    int pt_fd = open(p_pt, O_RDWR);
    int nm_fd = open(p_norm, O_RDWR);
    if (pt_fd < 0 || nm_fd < 0) {
        if (pt_fd >= 0) close(pt_fd);
        if (nm_fd >= 0) close(nm_fd);
        umount(mpath);
        atomic_store(&ctx.stop, 1);
        pthread_join(th, NULL);
        close(ffd); close(bfd);
        snprintf(det, sizeof(det), "open pt/norm failed errno=%d", errno);
        report_case(case_name, 0, det);
        return -1;
    }

    char rbuf[64], wbuf[64];
    for (int i = 0; i < ops_per_dir; i++) {
        memset(wbuf, 'B' + (i & 7), sizeof(wbuf));
        off_t off = (i == ops_per_dir - 1) ? 4096 : ((i * 13) % 2048);
        if (pwrite(pt_fd, wbuf, sizeof(wbuf), off) != sizeof(wbuf) ||
            pread(pt_fd, rbuf, sizeof(rbuf), off) != sizeof(rbuf) ||
            memcmp(rbuf, wbuf, sizeof(wbuf)) != 0) {
            snprintf(det, sizeof(det), "pt rw mismatch at iter %d errno=%d", i, errno);
            goto err_out;
        }
    }
    struct stat st_pt;
    if (fstat(pt_fd, &st_pt) != 0 || st_pt.st_size != 4160) {
        snprintf(det, sizeof(det), "pt fstat size=%lld expected 4160", (long long)st_pt.st_size);
        goto err_out;
    }
    char back_tail[64];
    if (pread(bfd, back_tail, 64, 4096) != 64 || memcmp(back_tail, rbuf, 64) != 0) {
        snprintf(det, sizeof(det), "backing file missing passthrough write");
        goto err_out;
    }

    /* Exercise non-passthrough file to verify daemon counter works */
    for (int i = 0; i < 10; i++) {
        if (pwrite(nm_fd, "NORM", 4, i * 4) != 4 || pread(nm_fd, rbuf, 4, i * 4) != 4) {
            snprintf(det, sizeof(det), "norm rw failed errno=%d", errno);
            goto err_out;
        }
    }

    int ptr = atomic_load(&ctx.pt_reads);
    int ptw = atomic_load(&ctx.pt_writes);
    int nmr = atomic_load(&ctx.norm_reads);
    int nmw = atomic_load(&ctx.norm_writes);
    int hpt = atomic_load(&ctx.init_kernel_has_pt);
    if (!hpt || ctx.backing_id <= 0 || ptr != 0 || ptw != 0 || nmr == 0 || nmw == 0) {
        snprintf(det, sizeof(det), "roundtrip check failed has_pt=%d bid=%d pt=(%d,%d) norm=(%d,%d)",
                 hpt, ctx.backing_id, ptr, ptw, nmr, nmw);
        goto err_out;
    }

    close(pt_fd);
    close(nm_fd);
    uint32_t bid_u32 = (uint32_t)ctx.backing_id;
    int close_rc = ioctl(ffd, FUSE_DEV_IOC_BACKING_CLOSE, &bid_u32);
    umount(mpath);
    atomic_store(&ctx.stop, 1);
    pthread_join(th, NULL);
    close(ffd);
    close(bfd);
    if (close_rc != 0) {
        snprintf(det, sizeof(det), "BACKING_CLOSE failed errno=%d", errno);
        report_case(case_name, 0, det);
        return -1;
    }
    snprintf(det, sizeof(det), "bid=%d ops=%d pt_roundtrips=%d/%d norm_roundtrips=%d/%d",
             ctx.backing_id, ops_per_dir * 2, ptr, ptw, nmr, nmw);
    if (strcmp(case_name, "INTERNAL") != 0) report_case(case_name, 1, det);
    return 0;

err_out:
    close(pt_fd); close(nm_fd);
    umount(mpath);
    atomic_store(&ctx.stop, 1);
    pthread_join(th, NULL);
    close(ffd); close(bfd);
    if (strcmp(case_name, "INTERNAL") != 0) report_case(case_name, 0, det);
    return -1;
}

/* =========================================================================
 * Case 5: Idmapped Mounts (open_tree + mount_setattr + chown reverse map)
 * ========================================================================= */
#ifndef OPEN_TREE_CLONE
#define OPEN_TREE_CLONE 1
#endif
#ifndef MOVE_MOUNT_F_EMPTY_PATH
#define MOVE_MOUNT_F_EMPTY_PATH 4
#endif
#ifndef MOUNT_ATTR_IDMAP
#define MOUNT_ATTR_IDMAP 0x00100000ULL
#endif
struct k_mount_attr_4eg {
    uint64_t attr_set;
    uint64_t attr_clr;
    uint64_t propagation;
    uint64_t userns_fd;
};

static int test_idmapped_mount(void) {
    char det[192];
    mkdir("/tmp/id_src", 0755);
    mkdir("/tmp/id_dst", 0755);
    int fd = open("/tmp/id_src/appfile", O_RDWR | O_CREAT | O_TRUNC, 0644);
    if (fd < 0 || fchown(fd, 42, 42) != 0) {
        if (fd >= 0) close(fd);
        report_case("idmapped_mount_uid_gid_shift", 0, "create/chown src failed");
        return -1;
    }
    close(fd);

    int ready_p[2], done_p[2];
    if (pipe(ready_p) != 0 || pipe(done_p) != 0) {
        report_case("idmapped_mount_uid_gid_shift", 0, "pipe failed");
        return -1;
    }
    pid_t upid = fork();
    if (upid == 0) {
        close(ready_p[0]); close(done_p[1]);
        char ok = (unshare(CLONE_NEWUSER) == 0) ? '1' : '0';
        (void)write(ready_p[1], &ok, 1);
        close(ready_p[1]);
        char c;
        (void)read(done_p[0], &c, 1);
        _exit(0);
    }
    close(ready_p[1]); close(done_p[0]);
    char ready_ch = 0;
    if (read(ready_p[0], &ready_ch, 1) != 1 || ready_ch != '1') {
        close(ready_p[0]);
        (void)write(done_p[1], "x", 1); close(done_p[1]); waitpid(upid, NULL, 0);
        report_case("idmapped_mount_uid_gid_shift", 0, "child unshare(CLONE_NEWUSER) failed");
        return -1;
    }
    close(ready_p[0]);

    char pbuf[96];
    snprintf(pbuf, sizeof(pbuf), "/proc/%d/setgroups", upid);
    (void)write_str_file(pbuf, "deny\n");
    snprintf(pbuf, sizeof(pbuf), "/proc/%d/uid_map", upid);
    (void)write_str_file(pbuf, "0 100000 65536\n");
    snprintf(pbuf, sizeof(pbuf), "/proc/%d/gid_map", upid);
    (void)write_str_file(pbuf, "0 200000 65536\n");
    snprintf(pbuf, sizeof(pbuf), "/proc/%d/ns/user", upid);
    int unsfd = open(pbuf, O_RDONLY);
    if (unsfd < 0) {
        (void)write(done_p[1], "x", 1); close(done_p[1]); waitpid(upid, NULL, 0);
        report_case("idmapped_mount_uid_gid_shift", 0, "open userns fd failed");
        return -1;
    }

    int tfd = (int)syscall(__NR_open_tree, AT_FDCWD, "/tmp/id_src", OPEN_TREE_CLONE);
    struct k_mount_attr_4eg ma = { .attr_set = MOUNT_ATTR_IDMAP, .userns_fd = (uint64_t)unsfd };
    int ms_rc = (tfd >= 0) ? (int)syscall(__NR_mount_setattr, tfd, "", AT_EMPTY_PATH, &ma, sizeof(ma)) : -1;
    int mm_rc = (ms_rc == 0) ? (int)syscall(__NR_move_mount, tfd, "", AT_FDCWD, "/tmp/id_dst", MOVE_MOUNT_F_EMPTY_PATH) : -1;
    if (tfd >= 0) close(tfd);
    close(unsfd);
    (void)write(done_p[1], "x", 1);
    close(done_p[1]);
    waitpid(upid, NULL, 0);

    if (tfd < 0 || ms_rc != 0 || mm_rc != 0) {
        snprintf(det, sizeof(det), "open_tree=%d mount_setattr=%d move_mount=%d errno=%d", tfd, ms_rc, mm_rc, errno);
        report_case("idmapped_mount_uid_gid_shift", 0, det);
        return -1;
    }

    struct stat st_view, st_base;
    if (stat("/tmp/id_dst/appfile", &st_view) != 0 || st_view.st_uid != 100042 || st_view.st_gid != 200042) {
        umount("/tmp/id_dst");
        snprintf(det, sizeof(det), "mapped stat expected 100042:200042 got %u:%u", st_view.st_uid, st_view.st_gid);
        report_case("idmapped_mount_uid_gid_shift", 0, det);
        return -1;
    }
    if (chown("/tmp/id_dst/appfile", 100077, 200088) != 0 ||
        stat("/tmp/id_src/appfile", &st_base) != 0 || st_base.st_uid != 77 || st_base.st_gid != 88) {
        umount("/tmp/id_dst");
        snprintf(det, sizeof(det), "reverse chown failed base=%u:%u errno=%d", st_base.st_uid, st_base.st_gid, errno);
        report_case("idmapped_mount_uid_gid_shift", 0, det);
        return -1;
    }
    umount("/tmp/id_dst");
    snprintf(det, sizeof(det), "42:42->%u:%u chown(100077:200088)->%u:%u",
             st_view.st_uid, st_view.st_gid, st_base.st_uid, st_base.st_gid);
    report_case("idmapped_mount_uid_gid_shift", 1, det);
    return 0;
}

/* =========================================================================
 * Case 6: Virtio-GPU Blob Resources, PRIME Export/Import & 60fps Pacing
 * ========================================================================= */
#define DRM_COMMAND_BASE 0x40
#define DRM_IOW(nr, sz)  _IOC(_IOC_WRITE, 'd', (nr), (sz))
#define DRM_IOWR(nr, sz) _IOC(_IOC_READ | _IOC_WRITE, 'd', (nr), (sz))

struct k_drm_set_client_cap { uint64_t capability; uint64_t value; };
struct k_drm_mode_card_res {
    uint64_t fb_id_ptr, crtc_id_ptr, connector_id_ptr, encoder_id_ptr;
    uint32_t count_fbs, count_crtcs, count_connectors, count_encoders;
    uint32_t min_width, max_width, min_height, max_height;
};
struct k_drm_mode_modeinfo {
    uint32_t clock;
    uint16_t hdisplay, hsync_start, hsync_end, htotal, hskew;
    uint16_t vdisplay, vsync_start, vsync_end, vtotal, vscan;
    uint32_t vrefresh, flags, type;
    char name[32];
};
struct k_drm_mode_get_conn {
    uint64_t encoders_ptr, modes_ptr, props_ptr, prop_values_ptr;
    uint32_t count_modes, count_props, count_encoders;
    uint32_t encoder_id, connector_id, connector_type, connector_type_id;
    uint32_t connection, mm_width, mm_height, subpixel, pad;
};
struct k_drm_mode_get_plane_res { uint64_t plane_id_ptr; uint32_t count_planes; };
struct k_drm_mode_obj_get_props {
    uint64_t props_ptr, prop_values_ptr;
    uint32_t count_props, obj_id, obj_type;
};
struct k_drm_mode_get_prop {
    uint64_t values_ptr, enum_blob_ptr;
    uint32_t prop_id, flags;
    char name[32];
    uint32_t count_values, count_enum_blobs;
};
struct k_drm_mode_fb_cmd2 {
    uint32_t fb_id, width, height, pixel_format, flags;
    uint32_t handles[4], pitches[4], offsets[4];
    uint64_t modifier[4];
};
struct k_drm_mode_create_blob { uint64_t data; uint32_t length; uint32_t blob_id; };
struct k_drm_mode_atomic {
    uint32_t flags, count_objs;
    uint64_t objs_ptr, count_props_ptr, props_ptr, prop_values_ptr, reserved, user_data;
};
struct k_drm_prime_handle { uint32_t handle; uint32_t flags; int32_t fd; };
struct k_drm_virtgpu_getparam { uint64_t param; uint64_t value; };
struct k_drm_virtgpu_map { uint64_t offset; uint32_t handle; uint32_t pad; };
struct k_drm_virtgpu_create_blob {
    uint32_t blob_mem, blob_flags, bo_handle, res_handle;
    uint64_t size;
    uint32_t pad, cmd_size;
    uint64_t cmd, blob_id, blob_hints;
};
struct k_drm_virtgpu_context_param { uint64_t param; uint64_t value; };
struct k_drm_virtgpu_context_init { uint64_t num_params; uint64_t ctx_set_params; };
struct k_drm_wait_vblank_req { uint32_t type, sequence; unsigned long signal; };
struct k_drm_wait_vblank_rep { uint32_t type, sequence; long tval_sec, tval_usec; };
union k_drm_wait_vblank { struct k_drm_wait_vblank_req request; struct k_drm_wait_vblank_rep reply; };

static uint32_t find_drm_prop(int fd, uint32_t oid, uint32_t otype, const char *name) {
    struct k_drm_mode_obj_get_props gp;
    uint32_t pids[64] = {0}; uint64_t pvals[64] = {0};
    memset(&gp, 0, sizeof(gp));
    gp.obj_id = oid; gp.obj_type = otype; gp.count_props = 64;
    gp.props_ptr = (uint64_t)(uintptr_t)pids; gp.prop_values_ptr = (uint64_t)(uintptr_t)pvals;
    if (ioctl(fd, DRM_IOWR(0xb9, sizeof(gp)), &gp) != 0) return 0;
    for (uint32_t i = 0; i < gp.count_props && i < 64; i++) {
        struct k_drm_mode_get_prop pr;
        memset(&pr, 0, sizeof(pr)); pr.prop_id = pids[i];
        if (ioctl(fd, DRM_IOWR(0xaa, sizeof(pr)), &pr) == 0 && strcmp(pr.name, name) == 0) {
            return pids[i];
        }
    }
    return 0;
}

static int test_virtio_gpu_blob_60fps(void) {
    char det[220];
    int fd = open("/dev/dri/card0", O_RDWR | O_CLOEXEC);
    if (fd < 0) {
        report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "open /dev/dri/card0 failed");
        return -1;
    }

    int32_t has_blob = 0, has_uuid = 0, has_ctx_init = 0, cap_mask = 0;
    struct k_drm_virtgpu_getparam gp1 = { 3 /* PARAM_RESOURCE_BLOB */, (uint64_t)(uintptr_t)&has_blob };
    struct k_drm_virtgpu_getparam gp_u = { 5 /* PARAM_RESOURCE_UUID */, (uint64_t)(uintptr_t)&has_uuid };
    struct k_drm_virtgpu_getparam gp2 = { 6 /* PARAM_CONTEXT_INIT */, (uint64_t)(uintptr_t)&has_ctx_init };
    struct k_drm_virtgpu_getparam gp3 = { 7 /* CAPSET_MASK */, (uint64_t)(uintptr_t)&cap_mask };
    if (ioctl(fd, DRM_IOWR(0x43, sizeof(gp1)), &gp1) != 0 ||
        ioctl(fd, DRM_IOWR(0x43, sizeof(gp_u)), &gp_u) != 0 ||
        ioctl(fd, DRM_IOWR(0x43, sizeof(gp2)), &gp2) != 0 ||
        ioctl(fd, DRM_IOWR(0x43, sizeof(gp3)), &gp3) != 0) {
        close(fd);
        snprintf(det, sizeof(det), "VIRTGPU_GETPARAM failed errno=%d", errno);
        report_case("virtio_gpu_blob_prime_60fps_pacing", 0, det);
        return -1;
    }

    int ctx_tested = 0;
    if (has_ctx_init && cap_mask != 0) {
        int cfd = open("/dev/dri/card0", O_RDWR | O_CLOEXEC);
        if (cfd >= 0) {
            uint64_t first_cap = (uint64_t)__builtin_ctz((unsigned)cap_mask);
            struct k_drm_virtgpu_context_param cp[2] = { {1, first_cap}, {2, 1} };
            struct k_drm_virtgpu_context_init ci = { 2, (uint64_t)(uintptr_t)cp };
            if (ioctl(cfd, DRM_IOWR(0x4b, sizeof(ci)), &ci) == 0) ctx_tested = 1;
            close(cfd);
        }
    }

    struct k_drm_set_client_cap cu = { 2 /* UNIVERSAL_PLANES */, 1 };
    struct k_drm_set_client_cap ca = { 3 /* ATOMIC */, 1 };
    ioctl(fd, DRM_IOW(0x0d, sizeof(cu)), &cu);
    ioctl(fd, DRM_IOW(0x0d, sizeof(ca)), &ca);

    struct k_drm_mode_card_res res; memset(&res, 0, sizeof(res));
    uint32_t crtcs[8]={0}, conns[8]={0}, encs[8]={0}, fbs[8]={0};
    ioctl(fd, DRM_IOWR(0xa0, sizeof(res)), &res);
    if (res.count_crtcs > 8) res.count_crtcs = 8;
    if (res.count_connectors > 8) res.count_connectors = 8;
    if (res.count_encoders > 8) res.count_encoders = 8;
    if (res.count_fbs > 8) res.count_fbs = 8;
    res.crtc_id_ptr = (uint64_t)(uintptr_t)crtcs;
    res.connector_id_ptr = (uint64_t)(uintptr_t)conns;
    res.encoder_id_ptr = (uint64_t)(uintptr_t)encs;
    res.fb_id_ptr = (uint64_t)(uintptr_t)fbs;
    if (ioctl(fd, DRM_IOWR(0xa0, sizeof(res)), &res) != 0 || !res.count_crtcs || !res.count_connectors) {
        close(fd);
        report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "GETRESOURCES failed");
        return -1;
    }

    struct k_drm_mode_get_conn conn; memset(&conn, 0, sizeof(conn));
    conn.connector_id = conns[0];
    struct k_drm_mode_modeinfo modes[16]; uint32_t cpr[32]={0}, cen[8]={0}; uint64_t cpv[32]={0};
    ioctl(fd, DRM_IOWR(0xa7, sizeof(conn)), &conn);
    if (conn.count_modes > 16) conn.count_modes = 16;
    if (conn.count_props > 32) conn.count_props = 32;
    if (conn.count_encoders > 8) conn.count_encoders = 8;
    conn.modes_ptr = (uint64_t)(uintptr_t)modes; conn.props_ptr = (uint64_t)(uintptr_t)cpr;
    conn.prop_values_ptr = (uint64_t)(uintptr_t)cpv; conn.encoders_ptr = (uint64_t)(uintptr_t)cen;
    if (ioctl(fd, DRM_IOWR(0xa7, sizeof(conn)), &conn) != 0 || !conn.count_modes) {
        close(fd);
        report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "GETCONNECTOR failed");
        return -1;
    }
    struct k_drm_mode_modeinfo mode = modes[0];
    uint32_t w = mode.hdisplay ? mode.hdisplay : 1024;
    uint32_t h = mode.vdisplay ? mode.vdisplay : 768;

    struct k_drm_mode_get_plane_res pres; memset(&pres, 0, sizeof(pres));
    uint32_t planes[16] = {0};
    ioctl(fd, DRM_IOWR(0xb5, sizeof(pres)), &pres);
    if (pres.count_planes > 16) pres.count_planes = 16;
    pres.plane_id_ptr = (uint64_t)(uintptr_t)planes;
    ioctl(fd, DRM_IOWR(0xb5, sizeof(pres)), &pres);
    uint32_t plane_id = planes[0];
    for (uint32_t i = 0; i < pres.count_planes; i++) {
        uint32_t pt = find_drm_prop(fd, planes[i], 0xeeeeeeeeU, "type");
        if (pt) {
            struct k_drm_mode_obj_get_props gp; uint32_t pi[32]={0}; uint64_t pv[32]={0};
            memset(&gp, 0, sizeof(gp)); gp.obj_id=planes[i]; gp.obj_type=0xeeeeeeeeU; gp.count_props=32;
            gp.props_ptr=(uint64_t)(uintptr_t)pi; gp.prop_values_ptr=(uint64_t)(uintptr_t)pv;
            if (ioctl(fd, DRM_IOWR(0xb9, sizeof(gp)), &gp) == 0) {
                for (uint32_t k = 0; k < gp.count_props && k < 32; k++)
                    if (pi[k] == pt && pv[k] == 1) { plane_id = planes[i]; goto found_pl; }
            }
        }
    }
found_pl:;

    uint32_t fb_ids[2] = {0, 0};
    uint32_t pitch = w * 4;
    uint64_t bsize = ((uint64_t)pitch * h + 4095ULL) & ~4095ULL;
    for (int i = 0; i < 2; i++) {
        uint32_t bo_handle = 0;
        uint64_t mmap_off = 0, map_sz = bsize;
        if (has_blob) {
            struct k_drm_virtgpu_create_blob cb; memset(&cb, 0, sizeof(cb));
            cb.blob_mem = 1; /* VIRTGPU_BLOB_MEM_GUEST */
            cb.blob_flags = 3; /* USE_MAPPABLE | USE_SHAREABLE */
            cb.size = bsize;
            if (ioctl(fd, DRM_IOWR(0x4a, sizeof(cb)), &cb) != 0 || cb.bo_handle == 0) {
                close(fd);
                snprintf(det, sizeof(det), "CREATE_BLOB failed errno=%d", errno);
                report_case("virtio_gpu_blob_prime_60fps_pacing", 0, det);
                return -1;
            }
            bo_handle = cb.bo_handle;
            struct k_drm_virtgpu_map mp = { 0, bo_handle, 0 };
            if (ioctl(fd, DRM_IOWR(0x41, sizeof(mp)), &mp) != 0) {
                close(fd);
                report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "VIRTGPU_MAP failed");
                return -1;
            }
            mmap_off = mp.offset;
        } else {
            /* Device has blob=0 on macOS QEMU without rutabaga/udmabuf; verify CREATE_BLOB rejects cleanly with EINVAL and test dumb+PRIME scanout */
            if (i == 0) {
                struct k_drm_virtgpu_create_blob cb; memset(&cb, 0, sizeof(cb));
                cb.blob_mem = 1; cb.blob_flags = 3; cb.size = 4096;
                if (ioctl(fd, DRM_IOWR(0x4a, sizeof(cb)), &cb) == 0 || errno != EINVAL) {
                    close(fd);
                    report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "CREATE_BLOB should fail EINVAL without feature");
                    return -1;
                }
            }
            struct { uint32_t height, width, bpp, flags, handle, pitch; uint64_t size; } cd = { h, w, 32, 0, 0, 0, 0 };
            if (ioctl(fd, DRM_IOWR(0xb2, sizeof(cd)), &cd) != 0 || cd.handle == 0) {
                close(fd);
                report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "CREATE_DUMB failed");
                return -1;
            }
            bo_handle = cd.handle;
            pitch = cd.pitch;
            map_sz = cd.size;
            struct { uint32_t handle, pad; uint64_t offset; } md = { bo_handle, 0, 0 };
            if (ioctl(fd, DRM_IOWR(0xb3, sizeof(md)), &md) != 0) {
                close(fd);
                report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "MAP_DUMB failed");
                return -1;
            }
            mmap_off = md.offset;
        }
        void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_SHARED, fd, (off_t)mmap_off);
        if (mem == MAP_FAILED) {
            close(fd);
            report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "mmap fb failed");
            return -1;
        }
        memset(mem, i ? 0xaa : 0x55, 4096);
        munmap(mem, map_sz);

        uint32_t fb_handle = bo_handle;
        if (i == 0) {
            struct k_drm_prime_handle ph = { bo_handle, O_CLOEXEC | O_RDWR, -1 };
            if (ioctl(fd, DRM_IOWR(0x2d, sizeof(ph)), &ph) != 0 || ph.fd < 0) {
                close(fd);
                report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "PRIME_HANDLE_TO_FD failed");
                return -1;
            }
            struct k_drm_prime_handle ih = { 0, 0, ph.fd };
            if (ioctl(fd, DRM_IOWR(0x2e, sizeof(ih)), &ih) != 0 || ih.handle == 0) {
                close(ph.fd); close(fd);
                report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "PRIME_FD_TO_HANDLE failed");
                return -1;
            }
            close(ph.fd);
            fb_handle = ih.handle;
        }

        struct k_drm_mode_fb_cmd2 fb2; memset(&fb2, 0, sizeof(fb2));
        fb2.width = w; fb2.height = h;
        fb2.pixel_format = 0x34325258U; /* XR24 = XRGB8888 */
        fb2.handles[0] = fb_handle; fb2.pitches[0] = pitch;
        if (ioctl(fd, DRM_IOWR(0xb8, sizeof(fb2)), &fb2) != 0 || fb2.fb_id == 0) {
            close(fd);
            report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "ADDFB2 failed");
            return -1;
        }
        fb_ids[i] = fb2.fb_id;
    }

    struct k_drm_mode_create_blob mblob = { (uint64_t)(uintptr_t)&mode, sizeof(mode), 0 };
    ioctl(fd, DRM_IOWR(0xbd, sizeof(mblob)), &mblob);

    uint32_t crtc_id = crtcs[0], conn_id = conns[0];
    uint32_t p_conn_crtc = find_drm_prop(fd, conn_id, 0xc0c0c0c0U, "CRTC_ID");
    uint32_t p_crtc_act = find_drm_prop(fd, crtc_id, 0xccccccccU, "ACTIVE");
    uint32_t p_crtc_mod = find_drm_prop(fd, crtc_id, 0xccccccccU, "MODE_ID");
    uint32_t p_crtc_ofp = find_drm_prop(fd, crtc_id, 0xccccccccU, "OUT_FENCE_PTR");
    uint32_t p_pl_fb = find_drm_prop(fd, plane_id, 0xeeeeeeeeU, "FB_ID");
    uint32_t p_pl_cr = find_drm_prop(fd, plane_id, 0xeeeeeeeeU, "CRTC_ID");
    uint32_t p_pl_sw = find_drm_prop(fd, plane_id, 0xeeeeeeeeU, "SRC_W");
    uint32_t p_pl_sh = find_drm_prop(fd, plane_id, 0xeeeeeeeeU, "SRC_H");
    uint32_t p_pl_cw = find_drm_prop(fd, plane_id, 0xeeeeeeeeU, "CRTC_W");
    uint32_t p_pl_ch = find_drm_prop(fd, plane_id, 0xeeeeeeeeU, "CRTC_H");

    int32_t out_fence = -1;
    uint32_t objs[3] = { conn_id, crtc_id, plane_id };
    uint32_t cnts[3] = { 1, p_crtc_ofp ? 3U : 2U, 6 };
    uint32_t pids[10] = { p_conn_crtc, p_crtc_act, p_crtc_mod, p_crtc_ofp,
                          p_pl_fb, p_pl_cr, p_pl_sw, p_pl_sh, p_pl_cw, p_pl_ch };
    uint64_t pvals[10] = { crtc_id, 1, mblob.blob_id, (uint64_t)(uintptr_t)&out_fence,
                           fb_ids[0], crtc_id, ((uint64_t)w)<<16, ((uint64_t)h)<<16, w, h };
    if (!p_crtc_ofp) {
        for (int k = 3; k < 9; k++) { pids[k] = pids[k + 1]; pvals[k] = pvals[k + 1]; }
    }
    struct k_drm_mode_atomic at; memset(&at, 0, sizeof(at));
    at.flags = 0x0400; /* ALLOW_MODESET */
    at.count_objs = 3;
    at.objs_ptr = (uint64_t)(uintptr_t)objs;
    at.count_props_ptr = (uint64_t)(uintptr_t)cnts;
    at.props_ptr = (uint64_t)(uintptr_t)pids;
    at.prop_values_ptr = (uint64_t)(uintptr_t)pvals;
    if (ioctl(fd, DRM_IOWR(0xbc, sizeof(at)), &at) != 0) {
        close(fd);
        snprintf(det, sizeof(det), "initial atomic modeset errno=%d", errno);
        report_case("virtio_gpu_blob_prime_60fps_pacing", 0, det);
        return -1;
    }
    if (out_fence >= 0) close(out_fence);

    /* Pace 10 blob flips against WAIT_VBLANK (~16.6ms/frame) */
    uint64_t t0 = now_ns();
    int fences_ok = 0;
    for (int f = 0; f < 10; f++) {
        out_fence = -1;
        uint32_t fobjs[2] = { crtc_id, plane_id };
        uint32_t fcnts[2] = { p_crtc_ofp ? 1U : 0U, 1 };
        uint32_t fpids[2] = { p_crtc_ofp ? p_crtc_ofp : p_pl_fb, p_pl_fb };
        uint64_t fpvals[2] = { p_crtc_ofp ? (uint64_t)(uintptr_t)&out_fence : fb_ids[f & 1], fb_ids[f & 1] };
        struct k_drm_mode_atomic fat; memset(&fat, 0, sizeof(fat));
        fat.count_objs = p_crtc_ofp ? 2 : 1;
        fat.objs_ptr = p_crtc_ofp ? (uint64_t)(uintptr_t)fobjs : (uint64_t)(uintptr_t)&fobjs[1];
        fat.count_props_ptr = p_crtc_ofp ? (uint64_t)(uintptr_t)fcnts : (uint64_t)(uintptr_t)&fcnts[1];
        fat.props_ptr = p_crtc_ofp ? (uint64_t)(uintptr_t)fpids : (uint64_t)(uintptr_t)&fpids[1];
        fat.prop_values_ptr = p_crtc_ofp ? (uint64_t)(uintptr_t)fpvals : (uint64_t)(uintptr_t)&fpvals[1];
        if (ioctl(fd, DRM_IOWR(0xbc, sizeof(fat)), &fat) != 0) {
            close(fd);
            report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "atomic flip failed");
            return -1;
        }
        if (out_fence >= 0) {
            struct pollfd pf = { out_fence, POLLIN, 0 };
            if (poll(&pf, 1, 200) > 0) fences_ok++;
            close(out_fence);
        }
        union k_drm_wait_vblank vbl; memset(&vbl, 0, sizeof(vbl));
        vbl.request.type = 1; /* RELATIVE */
        vbl.request.sequence = 1;
        if (ioctl(fd, DRM_IOWR(0x3a, sizeof(vbl)), &vbl) != 0) {
            close(fd);
            report_case("virtio_gpu_blob_prime_60fps_pacing", 0, "WAIT_VBLANK failed");
            return -1;
        }
    }
    uint64_t elapsed_ms = (now_ns() - t0) / 1000000ULL;
    close(fd);
    if (elapsed_ms < 80 || elapsed_ms > 500) {
        snprintf(det, sizeof(det), "10 frames took %llums (expected ~166ms)", (unsigned long long)elapsed_ms);
        report_case("virtio_gpu_blob_prime_60fps_pacing", 0, det);
        return -1;
    }
    snprintf(det, sizeof(det), "%ux%u blob=%d uuid=%d ctx=%d(%d)+PRIME 10flips=%llums fences=%d/10",
             w, h, has_blob, has_uuid, has_ctx_init, ctx_tested, (unsigned long long)elapsed_ms, fences_ok);
    report_case("virtio_gpu_blob_prime_60fps_pacing", 1, det);
    return 0;
}

/* =========================================================================
 * Case 7: Multitouch ABS_MT_* Type-B
 * ========================================================================= */
#define EV_SYN              0x00
#define EV_ABS              0x03
#define INPUT_PROP_DIRECT   1
#define ABS_MT_SLOT         0x2f
#define ABS_MT_POSITION_X   0x35
#define ABS_MT_POSITION_Y   0x36
#define ABS_MT_TRACKING_ID  0x39

struct k_input_event {
    int64_t tv_sec;
    int64_t tv_usec;
    uint16_t type;
    uint16_t code;
    int32_t value;
};
struct k_mtslots_req {
    uint32_t code;
    int32_t values[16];
};

static int test_bit_u8(const uint8_t *bits, size_t b) {
    return (bits[b / 8] >> (b % 8)) & 1;
}

static int test_multitouch_abs_mt(void) {
    char det[220];
    int mt_idx = -1;
    char devpath[64], name[64] = {0};
    for (int i = 0; i < 16; i++) {
        snprintf(devpath, sizeof(devpath), "/dev/input/event%d", i);
        int fd = open(devpath, O_RDONLY | O_NONBLOCK);
        if (fd < 0) continue;
        uint8_t evb[16] = {0}, absb[16] = {0};
        ioctl(fd, _IOC(_IOC_READ, 'E', 0x20, sizeof(evb)), evb);
        ioctl(fd, _IOC(_IOC_READ, 'E', 0x23, sizeof(absb)), absb);
        if (test_bit_u8(evb, EV_ABS) &&
            test_bit_u8(absb, ABS_MT_POSITION_X) &&
            test_bit_u8(absb, ABS_MT_TRACKING_ID)) {
            ioctl(fd, _IOC(_IOC_READ, 'E', 0x06, sizeof(name)), name);
            close(fd);
            mt_idx = i;
            break;
        }
        close(fd);
    }
    if (mt_idx < 0) {
        report_case("multitouch_abs_mt_type_b", 0, "no ABS_MT device under /dev/input/event*");
        return -1;
    }

    int rfd = open(devpath, O_RDONLY | O_NONBLOCK);
    int wfd = open(devpath, O_WRONLY);
    if (rfd < 0 || wfd < 0) {
        if (rfd >= 0) close(rfd);
        if (wfd >= 0) close(wfd);
        snprintf(det, sizeof(det), "open %s r/w failed errno=%d", devpath, errno);
        report_case("multitouch_abs_mt_type_b", 0, det);
        return -1;
    }

    uint8_t props[8] = {0};
    ioctl(rfd, _IOC(_IOC_READ, 'E', 0x09, sizeof(props)), props);
    if (!test_bit_u8(props, INPUT_PROP_DIRECT)) {
        close(rfd); close(wfd);
        report_case("multitouch_abs_mt_type_b", 0, "INPUT_PROP_DIRECT missing");
        return -1;
    }

    struct k_input_event seq[9] = {
        {0, 0, EV_ABS, ABS_MT_SLOT, 0},
        {0, 0, EV_ABS, ABS_MT_TRACKING_ID, 101},
        {0, 0, EV_ABS, ABS_MT_POSITION_X, 400},
        {0, 0, EV_ABS, ABS_MT_POSITION_Y, 500},
        {0, 0, EV_ABS, ABS_MT_SLOT, 1},
        {0, 0, EV_ABS, ABS_MT_TRACKING_ID, 102},
        {0, 0, EV_ABS, ABS_MT_POSITION_X, 900},
        {0, 0, EV_ABS, ABS_MT_POSITION_Y, 700},
        {0, 0, EV_SYN, 0, 0},
    };
    if (write(wfd, seq, sizeof(seq)) != (ssize_t)sizeof(seq)) {
        close(rfd); close(wfd);
        snprintf(det, sizeof(det), "inject write failed errno=%d", errno);
        report_case("multitouch_abs_mt_type_b", 0, det);
        return -1;
    }

    struct k_input_event rx[16];
    ssize_t rn = read(rfd, rx, sizeof(rx));
    if (rn < (ssize_t)sizeof(seq)) {
        close(rfd); close(wfd);
        snprintf(det, sizeof(det), "reader got %zdB expected >=%zuB", rn, sizeof(seq));
        report_case("multitouch_abs_mt_type_b", 0, det);
        return -1;
    }

    struct k_mtslots_req rx_x = { .code = ABS_MT_POSITION_X };
    struct k_mtslots_req rx_y = { .code = ABS_MT_POSITION_Y };
    struct k_mtslots_req rx_id = { .code = ABS_MT_TRACKING_ID };
    uint32_t ioc_mt = _IOC(_IOC_READ, 'E', 0x0a, sizeof(struct k_mtslots_req));
    if (ioctl(rfd, ioc_mt, &rx_x) != 0 || ioctl(rfd, ioc_mt, &rx_y) != 0 || ioctl(rfd, ioc_mt, &rx_id) != 0 ||
        rx_x.values[0] != 400 || rx_y.values[0] != 500 || rx_id.values[0] != 101 ||
        rx_x.values[1] != 900 || rx_y.values[1] != 700 || rx_id.values[1] != 102) {
        close(rfd); close(wfd);
        snprintf(det, sizeof(det), "EVIOCGMTSLOTS mismatch s0=(%d,%d,%d) s1=(%d,%d,%d)",
                 rx_x.values[0], rx_y.values[0], rx_id.values[0],
                 rx_x.values[1], rx_y.values[1], rx_id.values[1]);
        report_case("multitouch_abs_mt_type_b", 0, det);
        return -1;
    }
    close(rfd); close(wfd);
    snprintf(det, sizeof(det), "%s (%s) s0=(400,500,id=101) s1=(900,700,id=102)", devpath, name);
    report_case("multitouch_abs_mt_type_b", 1, det);
    return 0;
}

/* =========================================================================
 * Case 8: Virtio-snd AAudio Low-Latency MMAP PCM (status + control pages)
 * ========================================================================= */
#define SNDRV_PCM_IOCTL_INFO      0x81204101UL
#define SNDRV_PCM_IOCTL_HW_REFINE 0xc2604110UL
#define SNDRV_PCM_IOCTL_HW_PARAMS 0xc2604111UL
#define SNDRV_PCM_IOCTL_SW_PARAMS 0xc0884113UL
#define SNDRV_PCM_IOCTL_HWSYNC    0x00004122UL
#define SNDRV_PCM_IOCTL_PREPARE   0x00004140UL
#define SNDRV_PCM_IOCTL_START     0x00004142UL
#define SNDRV_PCM_IOCTL_DROP      0x00004143UL

struct k_snd_pcm_mmap_status {
    uint32_t state;
    int32_t pad1;
    uint64_t hw_ptr;
    int64_t tstamp_sec;
    int64_t tstamp_nsec;
    uint32_t suspended_state;
    int32_t pad3;
    int64_t audio_sec;
    int64_t audio_nsec;
};
struct k_snd_pcm_mmap_control {
    uint64_t appl_ptr;
    uint64_t avail_min;
};

static void snd_set_interval(uint8_t *hp, int idx, uint32_t lo, uint32_t hi) {
    size_t off = 260 + (size_t)idx * 12;
    uint32_t fl = 4; /* integer=1 */
    memcpy(hp + off, &lo, 4);
    memcpy(hp + off + 4, &hi, 4);
    memcpy(hp + off + 8, &fl, 4);
}

static int test_virtio_snd_mmap(void) {
    char det[220];
    int fd = open("/dev/snd/pcmC0D0p", O_RDWR);
    if (fd < 0) {
        report_case("virtio_snd_aaudio_mmap_pcm", 0, "open /dev/snd/pcmC0D0p failed");
        return -1;
    }

    uint8_t hp[608];
    memset(hp, 0, sizeof(hp));
    for (int m = 0; m < 3; m++) memset(hp + 4 + m * 32, 0xff, 32);
    for (int i = 0; i < 12; i++) snd_set_interval(hp, i, 0, UINT32_MAX);
    if (ioctl(fd, SNDRV_PCM_IOCTL_HW_REFINE, hp) != 0) {
        close(fd);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, "HW_REFINE failed");
        return -1;
    }

    uint32_t acc_mmap = 1U << 0; /* MMAP_INTERLEAVED */
    uint32_t fmt_s16  = 1U << 2; /* S16_LE */
    memset(hp + 4 + 0 * 32, 0, 32); memcpy(hp + 4 + 0 * 32, &acc_mmap, 4);
    memset(hp + 4 + 1 * 32, 0, 32); memcpy(hp + 4 + 1 * 32, &fmt_s16, 4);
    snd_set_interval(hp, 2 /* CHANNELS */, 2, 2);
    snd_set_interval(hp, 3 /* RATE */, 48000, 48000);
    snd_set_interval(hp, 5 /* PERIOD_SIZE */, 192, 192);
    snd_set_interval(hp, 7 /* PERIODS */, 4, 4);

    if (ioctl(fd, SNDRV_PCM_IOCTL_HW_PARAMS, hp) != 0) {
        close(fd);
        snprintf(det, sizeof(det), "HW_PARAMS failed errno=%d", errno);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, det);
        return -1;
    }
    uint32_t hp_info = 0;
    memcpy(&hp_info, hp + 520, 4);
    if ((hp_info & 0x00000083U) != 0x00000083U) { /* MMAP|MMAP_VALID|NO_PERIOD_WAKEUP */
        close(fd);
        snprintf(det, sizeof(det), "unexpected pcm info=0x%x (expected MMAP|NO_PERIOD_WAKEUP)", hp_info);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, det);
        return -1;
    }

    uint8_t sw[136]; memset(sw, 0, sizeof(sw));
    uint32_t tstamp_mode = 1, ps = 1;
    uint64_t avail_min = 192, start_th = 192, stop_th = 768;
    memcpy(sw + 0, &tstamp_mode, 4); memcpy(sw + 4, &ps, 4);
    memcpy(sw + 16, &avail_min, 8); memcpy(sw + 32, &start_th, 8); memcpy(sw + 40, &stop_th, 8);
    if (ioctl(fd, SNDRV_PCM_IOCTL_SW_PARAMS, sw) != 0) {
        close(fd);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, "SW_PARAMS failed");
        return -1;
    }

    int16_t *pcm = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0x0);
    volatile struct k_snd_pcm_mmap_status *mst =
        mmap(NULL, 4096, PROT_READ, MAP_SHARED, fd, (off_t)0x80000000ULL);
    volatile struct k_snd_pcm_mmap_control *mct =
        mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, (off_t)0x81000000ULL);
    if (pcm == MAP_FAILED || mst == MAP_FAILED || mct == MAP_FAILED) {
        if (pcm != MAP_FAILED) munmap(pcm, 4096);
        if (mst != MAP_FAILED) munmap((void *)mst, 4096);
        if (mct != MAP_FAILED) munmap((void *)mct, 4096);
        close(fd);
        snprintf(det, sizeof(det), "mmap data/status/ctrl failed errno=%d", errno);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, det);
        return -1;
    }

    if (ioctl(fd, SNDRV_PCM_IOCTL_PREPARE) != 0) {
        munmap(pcm, 4096); munmap((void *)mst, 4096); munmap((void *)mct, 4096); close(fd);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, "PREPARE failed");
        return -1;
    }
    uint32_t st_prep = mst->state;
    for (int f = 0; f < 768 * 2; f++) pcm[f] = (int16_t)((f & 31) * 200);
    /* Advance appl_ptr directly in mmap control page WITHOUT SYNC_PTR */
    __atomic_store_n(&mct->appl_ptr, (uint64_t)384, __ATOMIC_RELEASE);

    if (ioctl(fd, SNDRV_PCM_IOCTL_START) != 0) {
        munmap(pcm, 4096); munmap((void *)mst, 4096); munmap((void *)mct, 4096); close(fd);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, "START failed");
        return -1;
    }
    uint32_t st_run = mst->state;
    __atomic_store_n(&mct->appl_ptr, (uint64_t)768, __ATOMIC_RELEASE);

    uint64_t hw = 0;
    for (int w = 0; w < 40; w++) {
        (void)ioctl(fd, SNDRV_PCM_IOCTL_HWSYNC);
        hw = __atomic_load_n(&mst->hw_ptr, __ATOMIC_ACQUIRE);
        if (hw > 0) break;
        usleep(5000);
    }
    ioctl(fd, SNDRV_PCM_IOCTL_DROP);
    munmap(pcm, 4096);
    munmap((void *)mst, 4096);
    munmap((void *)mct, 4096);
    close(fd);

    if (st_prep != 2 || st_run != 3 || hw == 0) {
        snprintf(det, sizeof(det), "prep=%u run=%u hw_ptr=%llu", st_prep, st_run, (unsigned long long)hw);
        report_case("virtio_snd_aaudio_mmap_pcm", 0, det);
        return -1;
    }
    snprintf(det, sizeof(det), "48kHz/S16/192f(4ms) NO_PERIOD_WAKEUP mmap(data/status/ctrl) hw_ptr=%llu",
             (unsigned long long)hw);
    report_case("virtio_snd_aaudio_mmap_pcm", 1, det);
    return 0;
}

/* =========================================================================
 * Case 9: End-to-End 64-Bit Android APK Lifecycle + Binder RTT Benchmark
 * ========================================================================= */
#define DMA_HEAP_IOCTL_ALLOC 0xc0184800UL
#define BINDER_CTL_ADD         0xc1086201UL
#define BINDER_WRITE_READ      0xc0306201UL
#define BINDER_SET_CONTEXT_MGR 0x40046207UL
#define BINDER_FREEZE          0x400c620eUL
#define BINDER_GET_FROZEN_INFO 0xc00c620fUL

#define BC_TRANSACTION         0x40406300U
#define BC_REPLY               0x40406301U
#define BC_FREE_BUFFER         0x40086303U
#define BC_INCREFS             0x40046304U
#define BC_ACQUIRE             0x40046305U
#define BC_ENTER_LOOPER        0x0000630cU
#define BR_TRANSACTION         0x80407202U
#define BR_REPLY               0x80407203U
#define BR_DEAD_REPLY          0x00007205U
#define BR_TRANSACTION_COMPLETE 0x00007206U
#define BR_ACQUIRE             0x80107208U
#define BR_INCREFS             0x80107207U
#define BR_NOOP                0x0000720cU
#define BR_SPAWN_LOOPER        0x0000720dU
#define BR_FROZEN_REPLY        0x00007212U
#define BINDER_TYPE_BINDER     0x73622a85U
#define BINDER_TYPE_HANDLE     0x73682a85U
#define BINDER_TYPE_FD         0x66642a85U

struct k_binder_wr { int64_t write_size, write_consumed; uint64_t write_buffer; int64_t read_size, read_consumed; uint64_t read_buffer; };
struct k_flat_obj { uint32_t type, flags; uint64_t ptr, cookie; };
struct k_binder_txn { uint64_t target, cookie; uint32_t code, flags; int32_t sender_pid; uint32_t sender_euid; uint64_t data_size, offsets_size, data_ptr, offsets_ptr; };
struct k_binderfs_dev { char name[256]; uint32_t major, minor; };
struct k_binder_frz { uint32_t pid, enable, timeout_ms; };
struct k_binder_frz_st { uint32_t pid, sync_recv, async_recv; };
struct k_dma_alloc { uint64_t len; uint32_t fd, fd_flags; uint64_t heap_flags; };
struct k_sched_attr {
    uint32_t size, sched_policy; uint64_t sched_flags; int32_t sched_nice; uint32_t sched_priority;
    uint64_t sched_runtime, sched_deadline, sched_period; uint32_t sched_util_min, sched_util_max;
};

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a, vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static int setup_binder_node(char *out_path, size_t cap) {
    mkdir("/dev/binderfs_4eg", 0755);
    if (mount("binder", "/dev/binderfs_4eg", "binder", 0, NULL) == 0) {
        int ctl = open("/dev/binderfs_4eg/binder-control", O_RDWR);
        if (ctl >= 0) {
            struct k_binderfs_dev bd; memset(&bd, 0, sizeof(bd));
            snprintf(bd.name, sizeof(bd.name), "binder4eg");
            if (ioctl(ctl, BINDER_CTL_ADD, &bd) == 0) {
                close(ctl);
                snprintf(out_path, cap, "/dev/binderfs_4eg/binder4eg");
                return 0;
            }
            close(ctl);
        }
    }
    if (access("/dev/binder", F_OK) == 0) {
        snprintf(out_path, cap, "/dev/binder");
        return 0;
    }
    return -1;
}

static int run_binder_ping_bench(int bench_only) {
    char bpath[96];
    if (setup_binder_node(bpath, sizeof(bpath)) != 0) {
        if (bench_only) printf("BINDER_BENCH_UNAVAILABLE\n");
        else report_case("android_e2e_apk_lifecycle_and_doze", 0, "binderfs/binder unavailable");
        return -1;
    }

    int mgr_fd = open(bpath, O_RDWR | O_CLOEXEC);
    if (mgr_fd < 0 || mmap(NULL, 131072, PROT_READ, MAP_SHARED, mgr_fd, 0) == MAP_FAILED ||
        ioctl(mgr_fd, BINDER_SET_CONTEXT_MGR, 0) != 0) {
        if (mgr_fd >= 0) close(mgr_fd);
        if (bench_only) printf("BINDER_BENCH_UNAVAILABLE\n");
        else report_case("android_e2e_apk_lifecycle_and_doze", 0, "context mgr init failed");
        return -1;
    }
    uint32_t enter_cmd = BC_ENTER_LOOPER;
    struct k_binder_wr mwr = { 4, 0, (uint64_t)(uintptr_t)&enter_cmd, 0, 0, 0 };
    ioctl(mgr_fd, BINDER_WRITE_READ, &mwr);

    /* Service child process */
    int ready_p[2], stat_p[2];
    pipe(ready_p); pipe(stat_p);
    pid_t srv_pid = fork();
    if (srv_pid == 0) {
        close(mgr_fd); close(ready_p[0]); close(stat_p[0]);
        int sfd = open(bpath, O_RDWR | O_CLOEXEC);
        void *smap = mmap(NULL, 131072, PROT_READ, MAP_SHARED, sfd, 0);
        if (sfd < 0 || smap == MAP_FAILED) _exit(1);
        uint32_t cmd = BC_ENTER_LOOPER;
        struct k_binder_wr wr = { 4, 0, (uint64_t)(uintptr_t)&cmd, 0, 0, 0 };
        ioctl(sfd, BINDER_WRITE_READ, &wr);

        /* Register service handle #1 with context mgr (handle=0, code=1) */
        struct k_flat_obj obj = { BINDER_TYPE_BINDER, 0x100U, 0x1111ULL, 0x2222ULL };
        uint64_t off0 = 0;
        uint8_t tx_buf[4 + sizeof(struct k_binder_txn)];
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { 0, 0, 1, 0, 0, 0, sizeof(obj), 8, (uint64_t)(uintptr_t)&obj, (uint64_t)(uintptr_t)&off0 };
        memcpy(tx_buf, &tc, 4); memcpy(tx_buf + 4, &tx, sizeof(tx));
        uint8_t rbuf[512];
        wr.write_size = sizeof(tx_buf); wr.write_consumed = 0; wr.write_buffer = (uint64_t)(uintptr_t)tx_buf;
        wr.read_size = sizeof(rbuf); wr.read_consumed = 0; wr.read_buffer = (uint64_t)(uintptr_t)rbuf;
        ioctl(sfd, BINDER_WRITE_READ, &wr);
        (void)write(ready_p[1], "R", 1); close(ready_p[1]);

        uint32_t dma_ok = 0, pi_uclamp = 0;
        for (;;) {
            uint8_t wbuf[128]; size_t wlen = 0;
            struct k_binder_wr lwr = { 0, 0, 0, sizeof(rbuf), 0, (uint64_t)(uintptr_t)rbuf };
            if (ioctl(sfd, BINDER_WRITE_READ, &lwr) != 0) break;
            size_t pos = 0;
            while (pos + 4 <= (size_t)lwr.read_consumed) {
                uint32_t rc_code = 0; memcpy(&rc_code, rbuf + pos, 4); pos += 4;
                if (rc_code == BR_NOOP || rc_code == BR_TRANSACTION_COMPLETE || rc_code == BR_SPAWN_LOOPER) continue;
                if (rc_code == BR_ACQUIRE || rc_code == BR_INCREFS) { pos += 16; continue; }
                if (rc_code == BR_TRANSACTION) {
                    struct k_binder_txn rx; memcpy(&rx, rbuf + pos, sizeof(rx)); pos += sizeof(rx);
                    if (rx.code == 99 /* PING */) {
                        uint32_t seqv = 0;
                        if (rx.data_size >= 4) memcpy(&seqv, (const void *)(uintptr_t)rx.data_ptr, 4);
                        uint32_t rc_rep = BC_REPLY;
                        struct k_binder_txn rep_tx = { 0, 0, 0, 0, 0, 0, 4, 0, (uint64_t)(uintptr_t)&seqv, 0 };
                        uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rx.data_ptr;
                        memcpy(wbuf, &rc_rep, 4); memcpy(wbuf + 4, &rep_tx, sizeof(rep_tx));
                        wlen = 4 + sizeof(rep_tx);
                        memcpy(wbuf + wlen, &fb_cmd, 4); memcpy(wbuf + wlen + 4, &fptr, 8); wlen += 12;
                        struct k_binder_wr rwr = { (int64_t)wlen, 0, (uint64_t)(uintptr_t)wbuf, 0, 0, 0 };
                        ioctl(sfd, BINDER_WRITE_READ, &rwr);
                    } else if (rx.code == 100 /* DMA_FD + UCLAMP CHECK */) {
                        if (rx.offsets_size >= 8 && rx.data_size >= sizeof(struct k_flat_obj)) {
                            uint64_t o0 = *(const uint64_t *)(uintptr_t)rx.offsets_ptr;
                            struct k_flat_obj fdo; memcpy(&fdo, (const void *)(uintptr_t)(rx.data_ptr + o0), sizeof(fdo));
                            if (fdo.type == BINDER_TYPE_FD) {
                                int rxfd = (int)fdo.ptr;
                                void *m = mmap(NULL, 4096, PROT_READ, MAP_SHARED, rxfd, 0);
                                if (m != MAP_FAILED) {
                                    if (memcmp(m, "GRALLOC_OK", 10) == 0) dma_ok = 1;
                                    munmap(m, 4096);
                                }
                                close(rxfd);
                            }
                        }
                        struct k_sched_attr sa; memset(&sa, 0, sizeof(sa));
                        if (syscall(__NR_sched_getattr, 0, &sa, (unsigned)sizeof(sa), 0) == 0) {
                            pi_uclamp = sa.sched_util_min;
                        }
                        uint32_t res_v[2] = { dma_ok, pi_uclamp };
                        uint32_t rc_rep = BC_REPLY;
                        struct k_binder_txn rep_tx = { 0, 0, 0, 0, 0, 0, sizeof(res_v), 0, (uint64_t)(uintptr_t)res_v, 0 };
                        uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rx.data_ptr;
                        memcpy(wbuf, &rc_rep, 4); memcpy(wbuf + 4, &rep_tx, sizeof(rep_tx));
                        wlen = 4 + sizeof(rep_tx);
                        memcpy(wbuf + wlen, &fb_cmd, 4); memcpy(wbuf + wlen + 4, &fptr, 8); wlen += 12;
                        struct k_binder_wr rwr = { (int64_t)wlen, 0, (uint64_t)(uintptr_t)wbuf, 0, 0, 0 };
                        ioctl(sfd, BINDER_WRITE_READ, &rwr);
                    } else if (rx.code == 101 /* EXIT */) {
                        uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rx.data_ptr;
                        memcpy(wbuf, &fb_cmd, 4); memcpy(wbuf + 4, &fptr, 8);
                        struct k_binder_wr rwr = { 12, 0, (uint64_t)(uintptr_t)wbuf, 0, 0, 0 };
                        ioctl(sfd, BINDER_WRITE_READ, &rwr);
                        _exit(0);
                    }
                }
            }
        }
        _exit(0);
    }
    close(ready_p[1]); close(stat_p[1]);

    /* Context manager receives service registration and returns handle=1 to client lookup */
    uint32_t svc_handle = 0;
    {
        uint8_t rbuf[512];
        for (int tr = 0; tr < 4 && svc_handle == 0; tr++) {
            struct k_binder_wr wr = { 0, 0, 0, sizeof(rbuf), 0, (uint64_t)(uintptr_t)rbuf };
            ioctl(mgr_fd, BINDER_WRITE_READ, &wr);
            size_t pos = 0;
            while (pos + 4 <= (size_t)wr.read_consumed) {
                uint32_t rc_code = 0; memcpy(&rc_code, rbuf + pos, 4); pos += 4;
                if (rc_code == BR_NOOP || rc_code == BR_TRANSACTION_COMPLETE || rc_code == BR_SPAWN_LOOPER) continue;
                if (rc_code == BR_ACQUIRE || rc_code == BR_INCREFS) { pos += 16; continue; }
                if (rc_code == BR_TRANSACTION) {
                    struct k_binder_txn rx; memcpy(&rx, rbuf + pos, sizeof(rx)); pos += sizeof(rx);
                    if (rx.offsets_size >= 8) {
                        uint64_t o0 = *(const uint64_t *)(uintptr_t)rx.offsets_ptr;
                        struct k_flat_obj fo; memcpy(&fo, (const void *)(uintptr_t)(rx.data_ptr + o0), sizeof(fo));
                        if (fo.type == BINDER_TYPE_HANDLE) svc_handle = (uint32_t)fo.ptr;
                    }
                    if (svc_handle != 0) {
                        uint8_t rb_acq[16];
                        uint32_t c_inc = BC_INCREFS, c_acq = BC_ACQUIRE;
                        memcpy(rb_acq, &c_inc, 4); memcpy(rb_acq + 4, &svc_handle, 4);
                        memcpy(rb_acq + 8, &c_acq, 4); memcpy(rb_acq + 12, &svc_handle, 4);
                        struct k_binder_wr acq_wr = { 16, 0, (uint64_t)(uintptr_t)rb_acq, 0, 0, 0 };
                        ioctl(mgr_fd, BINDER_WRITE_READ, &acq_wr);
                    }
                    uint32_t rc_rep = BC_REPLY;
                    struct k_binder_txn rep_tx = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
                    uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rx.data_ptr;
                    uint8_t wb[128]; size_t wl = 4 + sizeof(rep_tx);
                    memcpy(wb, &rc_rep, 4); memcpy(wb + 4, &rep_tx, sizeof(rep_tx));
                    memcpy(wb + wl, &fb_cmd, 4); memcpy(wb + wl + 4, &fptr, 8); wl += 12;
                    struct k_binder_wr awr = { (int64_t)wl, 0, (uint64_t)(uintptr_t)wb, 0, 0, 0 };
                    ioctl(mgr_fd, BINDER_WRITE_READ, &awr);
                }
            }
        }
    }
    char rch = 0; (void)read(ready_p[0], &rch, 1); close(ready_p[0]);

    /* Use mgr_fd (which owns translated svc_handle) as caller Binder FD */
    int cfd = mgr_fd;
    if (svc_handle == 0) {
        svc_handle = 1;
    }

    /* Warmup + 200-iteration Binder synchronous PING RTT */
    uint64_t rtts[200];
    int ping_ok = 1;
    for (int iter = -10; iter < 200; iter++) {
        uint32_t seq = (uint32_t)(iter + 100), got_seq = 0;
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { svc_handle, 0, 99, 0, 0, 0, 4, 0, (uint64_t)(uintptr_t)&seq, 0 };
        uint8_t wb[4 + sizeof(tx)], rb[256];
        memcpy(wb, &tc, 4); memcpy(wb + 4, &tx, sizeof(tx));
        uint64_t t0 = now_ns();
        int done = 0, fail_rep = 0;
        struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        for (int poll_i = 0; poll_i < 8 && !done && !fail_rep; poll_i++) {
            if (ioctl(cfd, BINDER_WRITE_READ, &wr) != 0) { fail_rep = 1; break; }
            size_t pos = 0;
            while (pos + 4 <= (size_t)wr.read_consumed) {
                uint32_t rc_code = 0; memcpy(&rc_code, rb + pos, 4); pos += 4;
                if (rc_code == BR_NOOP || rc_code == BR_TRANSACTION_COMPLETE || rc_code == BR_SPAWN_LOOPER) continue;
                if (rc_code == BR_DEAD_REPLY || rc_code == BR_FROZEN_REPLY) { fail_rep = 1; break; }
                if (rc_code == BR_REPLY) {
                    struct k_binder_txn rep; memcpy(&rep, rb + pos, sizeof(rep)); pos += sizeof(rep);
                    if (rep.data_size >= 4) memcpy(&got_seq, (const void *)(uintptr_t)rep.data_ptr, 4);
                    uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rep.data_ptr;
                    uint8_t fbuf[12]; memcpy(fbuf, &fb_cmd, 4); memcpy(fbuf + 4, &fptr, 8);
                    struct k_binder_wr fwr = { 12, 0, (uint64_t)(uintptr_t)fbuf, 0, 0, 0 };
                    ioctl(cfd, BINDER_WRITE_READ, &fwr);
                    done = 1;
                }
            }
            wr.write_size = 0; wr.write_consumed = 0; wr.read_consumed = 0;
        }
        uint64_t dt = now_ns() - t0;
        if (!done || got_seq != seq) { ping_ok = 0; break; }
        if (iter >= 0) rtts[iter] = dt;
    }

    qsort(rtts, 200, sizeof(uint64_t), cmp_u64);
    double med_us = (double)rtts[100] / 1000.0;
    double p99_us = (double)rtts[198] / 1000.0;
    printf("BINDER_RTT_US median=%.2f p99=%.2f ok=%d\n", med_us, p99_us, ping_ok);
    fflush(stdout);

    if (bench_only) {
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn ex = { svc_handle, 0, 101, 1 /* TF_ONE_WAY */, 0, 0, 0, 0, 0, 0 };
        uint8_t wb[4 + sizeof(ex)], rb[64];
        memcpy(wb, &tc, 4); memcpy(wb + 4, &ex, sizeof(ex));
        struct k_binder_wr ewr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        ioctl(cfd, BINDER_WRITE_READ, &ewr);
        close(mgr_fd); waitpid(srv_pid, NULL, 0); close(stat_p[0]);
        return ping_ok ? 0 : -1;
    }

    /* Integrated Android E2E checks: PR_SET_VMA + dma_heap FD over Binder + uclamp PI + SELinux SO_PEERSEC + FUSE passthrough + Doze freeze */
    char det[256];
    void *jit = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int vma_ok = (jit != MAP_FAILED && prctl(0x53564d41 /* PR_SET_VMA */, 0, (unsigned long)jit, 65536, "dalvik-main") == 0);
    if (jit != MAP_FAILED) munmap(jit, 65536);

    int hfd = open("/dev/dma_heap/system", O_RDWR);
    struct k_dma_alloc da = { 65536, 0, O_RDWR | O_CLOEXEC, 0 };
    int dma_ok = 0;
    uint32_t pi_uclamp = 0;
    if (hfd >= 0 && ioctl(hfd, DMA_HEAP_IOCTL_ALLOC, &da) == 0) {
        void *gm = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, (int)da.fd, 0);
        if (gm != MAP_FAILED) {
            memcpy(gm, "GRALLOC_OK", 10);
            munmap(gm, 4096);
        }
        struct k_sched_attr sa = { .size = sizeof(sa), .sched_flags = 0x20ULL | 0x40ULL, .sched_util_min = 850, .sched_util_max = 1024 };
        syscall(__NR_sched_setattr, 0, &sa, 0);
        struct k_flat_obj fdo = { BINDER_TYPE_FD, 0, (uint64_t)da.fd, 0 };
        uint64_t o0 = 0;
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { svc_handle, 0, 100, 0x10U /* TF_ACCEPT_FDS */, 0, 0, sizeof(fdo), 8, (uint64_t)(uintptr_t)&fdo, (uint64_t)(uintptr_t)&o0 };
        uint8_t wb[4 + sizeof(tx)], rb[256];
        memcpy(wb, &tc, 4); memcpy(wb + 4, &tx, sizeof(tx));
        struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        for (int k = 0; k < 6; k++) {
            if (ioctl(cfd, BINDER_WRITE_READ, &wr) != 0) break;
            size_t pos = 0; int got = 0;
            while (pos + 4 <= (size_t)wr.read_consumed) {
                uint32_t rc_code = 0; memcpy(&rc_code, rb + pos, 4); pos += 4;
                if (rc_code == BR_NOOP || rc_code == BR_TRANSACTION_COMPLETE || rc_code == BR_SPAWN_LOOPER) continue;
                if (rc_code == BR_REPLY) {
                    struct k_binder_txn rep; memcpy(&rep, rb + pos, sizeof(rep)); pos += sizeof(rep);
                    if (rep.data_size >= 8) {
                        uint32_t rv[2]; memcpy(rv, (const void *)(uintptr_t)rep.data_ptr, 8);
                        dma_ok = (int)rv[0]; pi_uclamp = rv[1];
                    }
                    uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rep.data_ptr;
                    uint8_t fbuf[12]; memcpy(fbuf, &fb_cmd, 4); memcpy(fbuf + 4, &fptr, 8);
                    struct k_binder_wr fwr = { 12, 0, (uint64_t)(uintptr_t)fbuf, 0, 0, 0 };
                    ioctl(cfd, BINDER_WRITE_READ, &fwr);
                    got = 1; break;
                }
            }
            if (got) break;
            wr.write_size = 0; wr.write_consumed = 0; wr.read_consumed = 0;
        }
        close((int)da.fd);
    }
    if (hfd >= 0) close(hfd);

    int usock[2], sel_ok = 0;
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, usock) == 0) {
        char sec[128] = {0}; socklen_t sl = sizeof(sec);
        if (getsockopt(usock[0], SOL_SOCKET, 31 /* SO_PEERSEC */, sec, &sl) == 0 && sl > 0) sel_ok = 1;
        close(usock[0]); close(usock[1]);
    }

    int fuse_ok = (run_fuse_passthrough_test("INTERNAL", 64) == 0);

    /* Doze freeze: cgroup.freeze + BINDER_FREEZE -> BR_FROZEN_REPLY -> unfreeze + resume */
    mkdir("/sys/fs/cgroup/e2e_doze", 0755);
    char spid_s[32]; snprintf(spid_s, sizeof(spid_s), "%d\n", srv_pid);
    (void)write_str_file("/sys/fs/cgroup/e2e_doze/cgroup.procs", spid_s);
    (void)write_str_file("/sys/fs/cgroup/e2e_doze/cgroup.freeze", "1\n");
    struct k_binder_frz frz = { (uint32_t)srv_pid, 1, 100 };
    struct k_binder_frz_st fst = { (uint32_t)srv_pid, 0, 0 };
    int frz_ok = (ioctl(cfd, BINDER_FREEZE, &frz) == 0 && ioctl(cfd, BINDER_GET_FROZEN_INFO, &fst) == 0);
    int frozen_reply_seen = 0;
    if (frz_ok) {
        uint32_t seq = 777;
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { svc_handle, 0, 99, 0, 0, 0, 4, 0, (uint64_t)(uintptr_t)&seq, 0 };
        uint8_t wb[4 + sizeof(tx)], rb[128];
        memcpy(wb, &tc, 4); memcpy(wb + 4, &tx, sizeof(tx));
        struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        ioctl(cfd, BINDER_WRITE_READ, &wr);
        size_t pos = 0;
        while (pos + 4 <= (size_t)wr.read_consumed) {
            uint32_t rc_code = 0; memcpy(&rc_code, rb + pos, 4); pos += 4;
            if (rc_code == BR_FROZEN_REPLY) frozen_reply_seen = 1;
            else if (rc_code == BR_REPLY) pos += sizeof(struct k_binder_txn);
        }
    }
    frz.enable = 0;
    ioctl(cfd, BINDER_FREEZE, &frz);
    (void)write_str_file("/sys/fs/cgroup/e2e_doze/cgroup.freeze", "0\n");

    int resume_ok = 0;
    {
        uint32_t seq = 888, got = 0;
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { svc_handle, 0, 99, 0, 0, 0, 4, 0, (uint64_t)(uintptr_t)&seq, 0 };
        uint8_t wb[4 + sizeof(tx)], rb[256];
        memcpy(wb, &tc, 4); memcpy(wb + 4, &tx, sizeof(tx));
        struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        for (int k = 0; k < 6; k++) {
            if (ioctl(cfd, BINDER_WRITE_READ, &wr) != 0) break;
            size_t pos = 0;
            while (pos + 4 <= (size_t)wr.read_consumed) {
                uint32_t rc_code = 0; memcpy(&rc_code, rb + pos, 4); pos += 4;
                if (rc_code == BR_NOOP || rc_code == BR_TRANSACTION_COMPLETE || rc_code == BR_SPAWN_LOOPER) continue;
                if (rc_code == BR_REPLY) {
                    struct k_binder_txn rep; memcpy(&rep, rb + pos, sizeof(rep)); pos += sizeof(rep);
                    if (rep.data_size >= 4) memcpy(&got, (const void *)(uintptr_t)rep.data_ptr, 4);
                    if (got == seq) resume_ok = 1;
                }
            }
            if (resume_ok) break;
            wr.write_size = 0; wr.write_consumed = 0; wr.read_consumed = 0;
        }
    }

    uint32_t tc = BC_TRANSACTION;
    struct k_binder_txn ex = { svc_handle, 0, 101, 1 /* TF_ONE_WAY */, 0, 0, 0, 0, 0, 0 };
    uint8_t wb[4 + sizeof(ex)], rb[64];
    memcpy(wb, &tc, 4); memcpy(wb + 4, &ex, sizeof(ex));
    struct k_binder_wr ewr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
    ioctl(cfd, BINDER_WRITE_READ, &ewr);
    close(mgr_fd); waitpid(srv_pid, NULL, 0); close(stat_p[0]);
    umount("/dev/binderfs_4eg");

    int all_ok = ping_ok && vma_ok && dma_ok && (pi_uclamp >= 850) && sel_ok &&
                 fuse_ok && frz_ok && frozen_reply_seen && resume_ok;
    snprintf(det, sizeof(det),
             "vma=%d dma=%d pi_uclamp=%u sel=%d fuse=%d frz=%d(%d) resume=%d rtt_med=%.1fus p99=%.1fus",
             vma_ok, dma_ok, pi_uclamp, sel_ok, fuse_ok, frz_ok, frozen_reply_seen, resume_ok, med_us, p99_us);
    report_case("android_e2e_apk_lifecycle_and_doze", all_ok, det);
    return all_ok ? 0 : -1;
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    if (argc > 1 && strcmp(argv[1], "--binder-bench-only") == 0) {
        return run_binder_ping_bench(1) == 0 ? 0 : 1;
    }
    int fails = 0;
    if (test_bpf_lpm_trie() != 0) fails++;
    if (test_bpf_cgroup_sock_addr() != 0) fails++;
    if (test_fwmark_policy_routing() != 0) fails++;
    if (run_fuse_passthrough_test("fuse_passthrough_zero_roundtrip", 250) != 0) fails++;
    if (test_idmapped_mount() != 0) fails++;
    if (test_virtio_gpu_blob_60fps() != 0) fails++;
    if (test_multitouch_abs_mt() != 0) fails++;
    if (test_virtio_snd_mmap() != 0) fails++;
    if (run_binder_ping_bench(0) != 0) fails++;
    return fails ? 1 : 0;
}
