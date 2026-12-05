#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/netlink.h>
#include <linux/rtnetlink.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/sendfile.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

static void emit(const char *name, const char *status, int rc, int err, const char *detail) {
    printf("NETDIFF_CASE %s %s rc=%d errno=%d detail=%s\n",
           name, status, rc, err, detail ? detail : "-");
    fflush(stdout);
}

static int tcp4_listen_loopback(uint16_t *port_out) {
    int s = socket(AF_INET, SOCK_STREAM, 0);
    if (s < 0) return -1;
    int one = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in sa = {0};
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = 0;
    if (bind(s, (struct sockaddr *)&sa, sizeof(sa)) < 0) { close(s); return -1; }
    if (listen(s, 8) < 0) { close(s); return -1; }
    socklen_t sl = sizeof(sa);
    if (getsockname(s, (struct sockaddr *)&sa, &sl) < 0) { close(s); return -1; }
    *port_out = ntohs(sa.sin_port);
    return s;
}

static int tcp4_connect_loopback(uint16_t port) {
    int c = socket(AF_INET, SOCK_STREAM, 0);
    if (c < 0) return -1;
    struct sockaddr_in sa = {0};
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = htons(port);
    if (connect(c, (struct sockaddr *)&sa, sizeof(sa)) < 0) { close(c); return -1; }
    return c;
}

static void test_tcp4_loopback_echo(void) {
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    if (ls < 0) { emit("tcp4_loopback_echo", "FAIL", -1, errno, "listen"); return; }
    int c = tcp4_connect_loopback(port);
    if (c < 0) { int e = errno; close(ls); emit("tcp4_loopback_echo", "FAIL", -1, e, "connect"); return; }
    int a = accept(ls, NULL, NULL);
    if (a < 0) { int e = errno; close(c); close(ls); emit("tcp4_loopback_echo", "FAIL", -1, e, "accept"); return; }
    const char *msg = "levia-tcp4-echo-payload";
    size_t len = strlen(msg);
    if (send(c, msg, len, 0) != (ssize_t)len) { int e = errno; close(a); close(c); close(ls); emit("tcp4_loopback_echo", "FAIL", -1, e, "send"); return; }
    char buf[64] = {0};
    ssize_t n = recv(a, buf, sizeof(buf), 0);
    int ok = (n == (ssize_t)len && memcmp(buf, msg, len) == 0);
    close(a); close(c); close(ls);
    emit("tcp4_loopback_echo", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : errno, ok ? "ok" : "mismatch");
}

static void test_tcp4_half_close(void) {
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    int c = tcp4_connect_loopback(port);
    int a = accept(ls, NULL, NULL);
    if (ls < 0 || c < 0 || a < 0) {
        if (ls >= 0) close(ls);
        if (c >= 0) close(c);
        if (a >= 0) close(a);
        emit("tcp4_half_close", "FAIL", -1, errno, "setup");
        return;
    }
    send(c, "ping", 4, 0);
    shutdown(c, SHUT_WR);
    char buf[16] = {0};
    ssize_t n1 = recv(a, buf, sizeof(buf), 0);
    ssize_t n2 = recv(a, buf, sizeof(buf), 0); /* expect 0 EOF */
    send(a, "pong", 4, 0);
    char rbuf[16] = {0};
    ssize_t n3 = recv(c, rbuf, sizeof(rbuf), 0);
    int ok = (n1 == 4 && n2 == 0 && n3 == 4 && memcmp(rbuf, "pong", 4) == 0);
    close(a); close(c); close(ls);
    emit("tcp4_half_close", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "halfclose_mismatch");
}

static void test_tcp4_sockopts(void) {
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    int c = tcp4_connect_loopback(port);
    int a = accept(ls, NULL, NULL);
    if (ls < 0 || c < 0 || a < 0) {
        if (ls >= 0) close(ls);
        if (c >= 0) close(c);
        if (a >= 0) close(a);
        emit("tcp4_sockopts", "FAIL", -1, errno, "setup");
        return;
    }
    int nd = 1, nd_get = 0;
    socklen_t nl = sizeof(nd_get);
    int r1 = setsockopt(c, IPPROTO_TCP, TCP_NODELAY, &nd, sizeof(nd));
    int r2 = getsockopt(c, IPPROTO_TCP, TCP_NODELAY, &nd_get, &nl);
    int rbuf = 32768, rbuf_get = 0;
    socklen_t rl = sizeof(rbuf_get);
    int r3 = setsockopt(c, SOL_SOCKET, SO_RCVBUF, &rbuf, sizeof(rbuf));
    int r4 = getsockopt(c, SOL_SOCKET, SO_RCVBUF, &rbuf_get, &rl);
    struct sockaddr_in laddr = {0}, paddr = {0};
    socklen_t ll = sizeof(laddr), pl = sizeof(paddr);
    int r5 = getsockname(c, (struct sockaddr *)&laddr, &ll);
    int r6 = getpeername(c, (struct sockaddr *)&paddr, &pl);
    int ok = (r1 == 0 && r2 == 0 && nd_get != 0 && r3 == 0 && r4 == 0 && rbuf_get > 0
              && r5 == 0 && r6 == 0 && ntohs(paddr.sin_port) == port);
    close(a); close(c); close(ls);
    emit("tcp4_sockopts", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : errno, ok ? "ok" : "opt_fail");
}

static void test_tcp4_msg_flags(void) {
    signal(SIGPIPE, SIG_IGN);
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    int c = tcp4_connect_loopback(port);
    int a = accept(ls, NULL, NULL);
    if (ls < 0 || c < 0 || a < 0) {
        if (ls >= 0) close(ls);
        if (c >= 0) close(c);
        if (a >= 0) close(a);
        emit("tcp4_msg_flags", "FAIL", -1, errno, "setup");
        return;
    }
    char tmp[8];
    errno = 0;
    ssize_t r_dw = recv(a, tmp, sizeof(tmp), MSG_DONTWAIT);
    int e_dw = errno;
    send(c, "ABCD", 4, 0);
    char pk[8] = {0}, rd[8] = {0};
    ssize_t r_pk = recv(a, pk, 4, MSG_PEEK);
    ssize_t r_rd = recv(a, rd, 4, 0);
    close(a);
    /* Give peer FIN a moment to arrive on loopback */
    usleep(5000);
    errno = 0;
    ssize_t r_pipe = send(c, "X", 1, MSG_NOSIGNAL);
    int e_pipe = errno;
    if (r_pipe > 0) {
        usleep(5000);
        errno = 0;
        r_pipe = send(c, "Y", 1, MSG_NOSIGNAL);
        e_pipe = errno;
    }
    close(c); close(ls);
    int ok = (r_dw == -1 && (e_dw == EAGAIN || e_dw == EWOULDBLOCK) &&
              r_pk == 4 && r_rd == 4 && memcmp(pk, "ABCD", 4) == 0 && memcmp(rd, "ABCD", 4) == 0 &&
              r_pipe == -1 && (e_pipe == EPIPE || e_pipe == ECONNRESET));
    char det[96];
    snprintf(det, sizeof(det), "dw=%zd/%d,pk=%zd,rd=%zd,pipe=%zd/%d", r_dw, e_dw, r_pk, r_rd, r_pipe, e_pipe);
    emit("tcp4_msg_flags", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : e_pipe, det);
}

static void test_tcp4_epoll_rdhup(void) {
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    int c = tcp4_connect_loopback(port);
    int a = accept(ls, NULL, NULL);
    int ep = epoll_create1(EPOLL_CLOEXEC);
    if (ls < 0 || c < 0 || a < 0 || ep < 0) {
        if (ls >= 0) close(ls);
        if (c >= 0) close(c);
        if (a >= 0) close(a);
        if (ep >= 0) close(ep);
        emit("tcp4_epoll_rdhup", "FAIL", -1, errno, "setup");
        return;
    }
    struct epoll_event ev = {.events = EPOLLIN | EPOLLRDHUP, .data.fd = a};
    epoll_ctl(ep, EPOLL_CTL_ADD, a, &ev);
    shutdown(c, SHUT_WR);
    struct epoll_event out[4];
    int n = epoll_wait(ep, out, 4, 500);
    int ok = (n >= 1 && (out[0].events & (EPOLLIN | EPOLLRDHUP | EPOLLHUP)));
    char det[64];
    snprintf(det, sizeof(det), "n=%d,ev=0x%x", n, n > 0 ? out[0].events : 0);
    close(ep); close(a); close(c); close(ls);
    emit("tcp4_epoll_rdhup", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
}

static void test_tcp4_sendfile(void) {
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    int c = tcp4_connect_loopback(port);
    int a = accept(ls, NULL, NULL);
    int fd = open("/tmp/netdiff_sf.bin", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (ls < 0 || c < 0 || a < 0 || fd < 0) {
        if (ls >= 0) close(ls);
        if (c >= 0) close(c);
        if (a >= 0) close(a);
        if (fd >= 0) close(fd);
        emit("tcp4_sendfile", "FAIL", -1, errno, "setup");
        return;
    }
    char src[8192];
    for (size_t i = 0; i < sizeof(src); i++) src[i] = (char)((i * 13 + 7) & 0xff);
    write(fd, src, sizeof(src));
    lseek(fd, 0, SEEK_SET);
    off_t off = 0;
    ssize_t sent = sendfile(c, fd, &off, sizeof(src));
    char dst[8192] = {0};
    size_t got = 0;
    while (got < sizeof(dst)) {
        ssize_t r = recv(a, dst + got, sizeof(dst) - got, 0);
        if (r <= 0) break;
        got += (size_t)r;
    }
    int ok = (sent == (ssize_t)sizeof(src) && got == sizeof(dst) && memcmp(src, dst, sizeof(src)) == 0);
    close(fd); unlink("/tmp/netdiff_sf.bin");
    close(a); close(c); close(ls);
    emit("tcp4_sendfile", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : errno, ok ? "ok" : "mismatch");
}

static void test_tcp6_loopback_echo(void) {
    int ls = socket(AF_INET6, SOCK_STREAM, 0);
    if (ls < 0) { emit("tcp6_loopback_echo", "FAIL", -1, errno, "socket"); return; }
    int one = 1;
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in6 sa = {0};
    sa.sin6_family = AF_INET6;
    sa.sin6_addr = in6addr_loopback;
    if (bind(ls, (struct sockaddr *)&sa, sizeof(sa)) < 0 || listen(ls, 4) < 0) {
        int e = errno; close(ls); emit("tcp6_loopback_echo", "FAIL", -1, e, "bind_listen"); return;
    }
    socklen_t sl = sizeof(sa);
    getsockname(ls, (struct sockaddr *)&sa, &sl);
    int c = socket(AF_INET6, SOCK_STREAM, 0);
    if (connect(c, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        int e = errno; close(c); close(ls); emit("tcp6_loopback_echo", "FAIL", -1, e, "connect"); return;
    }
    int a = accept(ls, NULL, NULL);
    send(c, "ipv6ok", 6, 0);
    char buf[16] = {0};
    ssize_t n = recv(a, buf, sizeof(buf), 0);
    int ok = (n == 6 && memcmp(buf, "ipv6ok", 6) == 0);
    close(a); close(c); close(ls);
    emit("tcp6_loopback_echo", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "mismatch");
}

static void test_udp6_loopback(void) {
    int s = socket(AF_INET6, SOCK_DGRAM, 0);
    int c = socket(AF_INET6, SOCK_DGRAM, 0);
    if (s < 0 || c < 0) {
        if (s >= 0) close(s);
        if (c >= 0) close(c);
        emit("udp6_loopback", "FAIL", -1, errno, "socket"); return;
    }
    struct sockaddr_in6 sa = {0};
    sa.sin6_family = AF_INET6;
    sa.sin6_addr = in6addr_loopback;
    if (bind(s, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        int e = errno; close(s); close(c); emit("udp6_loopback", "FAIL", -1, e, "bind"); return;
    }
    socklen_t sl = sizeof(sa);
    getsockname(s, (struct sockaddr *)&sa, &sl);
    sendto(c, "u6pkt", 5, 0, (struct sockaddr *)&sa, sizeof(sa));
    char buf[16] = {0};
    struct sockaddr_in6 src = {0};
    socklen_t srcl = sizeof(src);
    ssize_t n = recvfrom(s, buf, sizeof(buf), 0, (struct sockaddr *)&src, &srcl);
    int ok = (n == 5 && memcmp(buf, "u6pkt", 5) == 0);
    close(s); close(c);
    emit("udp6_loopback", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "mismatch");
}

static void test_ipv6_v6only(void) {
    int s = socket(AF_INET6, SOCK_STREAM, 0);
    if (s < 0) { emit("ipv6_v6only", "FAIL", -1, errno, "socket"); return; }
    int v = 1;
    int r1 = setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, &v, sizeof(v));
    int gv = -1;
    socklen_t gl = sizeof(gv);
    int r2 = getsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, &gv, &gl);
    struct sockaddr_in6 sa = {0};
    sa.sin6_family = AF_INET6;
    sa.sin6_addr = in6addr_any;
    int r3 = bind(s, (struct sockaddr *)&sa, sizeof(sa));
    int ok = (r1 == 0 && r2 == 0 && gv == 1 && r3 == 0);
    close(s);
    emit("ipv6_v6only", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : errno, ok ? "ok" : "v6only_fail");
}

static void test_udp4_connected_and_msg_trunc(void) {
    int s = socket(AF_INET, SOCK_DGRAM, 0);
    int c = socket(AF_INET, SOCK_DGRAM, 0);
    if (s < 0 || c < 0) { emit("udp4_basic_and_trunc", "FAIL", -1, errno, "socket"); return; }
    struct sockaddr_in sa = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    bind(s, (struct sockaddr *)&sa, sizeof(sa));
    socklen_t sl = sizeof(sa);
    getsockname(s, (struct sockaddr *)&sa, &sl);
    connect(c, (struct sockaddr *)&sa, sizeof(sa));
    send(c, "0123456789ABCDEF", 16, 0);
    char small[4] = {0};
    ssize_t n = recv(s, small, sizeof(small), MSG_TRUNC);
    int ok = (n == 16 && memcmp(small, "0123", 4) == 0);
    close(s); close(c);
    emit("udp4_basic_and_trunc", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "trunc_mismatch");
}

static void test_udp4_reuseport(void) {
    int s1 = socket(AF_INET, SOCK_DGRAM, 0);
    int s2 = socket(AF_INET, SOCK_DGRAM, 0);
    int one = 1;
    setsockopt(s1, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    setsockopt(s1, SOL_SOCKET, SO_REUSEPORT, &one, sizeof(one));
    setsockopt(s2, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    setsockopt(s2, SOL_SOCKET, SO_REUSEPORT, &one, sizeof(one));
    struct sockaddr_in sa = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    int r1 = bind(s1, (struct sockaddr *)&sa, sizeof(sa));
    socklen_t sl = sizeof(sa);
    getsockname(s1, (struct sockaddr *)&sa, &sl);
    int r2 = bind(s2, (struct sockaddr *)&sa, sizeof(sa));
    int ok = (r1 == 0 && r2 == 0);
    close(s1); close(s2);
    emit("udp4_reuseport", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : errno, ok ? "ok" : "bind_fail");
}

static void test_udp4_sendmsg_pktinfo(void) {
    int s = socket(AF_INET, SOCK_DGRAM, 0);
    int c = socket(AF_INET, SOCK_DGRAM, 0);
    int one = 1;
    setsockopt(s, IPPROTO_IP, IP_PKTINFO, &one, sizeof(one));
    struct sockaddr_in sa = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    bind(s, (struct sockaddr *)&sa, sizeof(sa));
    socklen_t sl = sizeof(sa);
    getsockname(s, (struct sockaddr *)&sa, &sl);

    char p1[] = "hello-", p2[] = "iov";
    struct iovec siov[2] = {{p1, 6}, {p2, 3}};
    struct msghdr smsg = {0};
    smsg.msg_name = &sa;
    smsg.msg_namelen = sizeof(sa);
    smsg.msg_iov = siov;
    smsg.msg_iovlen = 2;
    ssize_t sn = sendmsg(c, &smsg, 0);

    char rb[32] = {0}, cbuf[128] = {0};
    struct iovec riov = {rb, sizeof(rb)};
    struct msghdr rmsg = {0};
    rmsg.msg_iov = &riov;
    rmsg.msg_iovlen = 1;
    rmsg.msg_control = cbuf;
    rmsg.msg_controllen = sizeof(cbuf);
    ssize_t rn = recvmsg(s, &rmsg, 0);
    int got_pktinfo = 0;
    for (struct cmsghdr *cm = CMSG_FIRSTHDR(&rmsg); cm; cm = CMSG_NXTHDR(&rmsg, cm)) {
        if (cm->cmsg_level == IPPROTO_IP && cm->cmsg_type == IP_PKTINFO) got_pktinfo = 1;
    }
    int ok = (sn == 9 && rn == 9 && memcmp(rb, "hello-iov", 9) == 0 && got_pktinfo);
    close(s); close(c);
    emit("udp4_sendmsg_pktinfo", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "pktinfo_missing");
}

static void test_unix_sockets(void) {
    /* Stream + Dgram + Seqpacket + Abstract + SCM_RIGHTS + SO_PEERCRED */
    unlink("/tmp/nd_stream.sock");
    int ls = socket(AF_UNIX, SOCK_STREAM, 0);
    struct sockaddr_un sun = {.sun_family = AF_UNIX};
    strcpy(sun.sun_path, "/tmp/nd_stream.sock");
    bind(ls, (struct sockaddr *)&sun, sizeof(sun));
    listen(ls, 4);
    int c = socket(AF_UNIX, SOCK_STREAM, 0);
    connect(c, (struct sockaddr *)&sun, sizeof(sun));
    int a = accept(ls, NULL, NULL);
    send(c, "ustream", 7, 0);
    char ub[16] = {0};
    ssize_t un = recv(a, ub, sizeof(ub), 0);
    struct ucred cred = {0};
    socklen_t cl = sizeof(cred);
    int pc_rc = getsockopt(a, SOL_SOCKET, SO_PEERCRED, &cred, &cl);
    int st_ok = (un == 7 && memcmp(ub, "ustream", 7) == 0 && pc_rc == 0 && cred.pid == getpid());
    close(a); close(c); close(ls); unlink("/tmp/nd_stream.sock");
    emit("unix_stream_and_peercred", st_ok ? "PASS" : "FAIL", st_ok ? 0 : -1, 0, st_ok ? "ok" : "fail");

    /* Abstract namespace */
    int als = socket(AF_UNIX, SOCK_STREAM, 0);
    struct sockaddr_un asun = {.sun_family = AF_UNIX};
    const char *aname = "levia_nd_abs";
    asun.sun_path[0] = '\0';
    memcpy(asun.sun_path + 1, aname, strlen(aname));
    socklen_t alen = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + 1 + strlen(aname));
    int br = bind(als, (struct sockaddr *)&asun, alen);
    int lr = listen(als, 2);
    int ac = socket(AF_UNIX, SOCK_STREAM, 0);
    int cr = connect(ac, (struct sockaddr *)&asun, alen);
    int aa = accept(als, NULL, NULL);
    send(ac, "abs", 3, 0);
    char ab[8] = {0};
    ssize_t arn = recv(aa, ab, sizeof(ab), 0);
    int abs_ok = (br == 0 && lr == 0 && cr == 0 && aa >= 0 && arn == 3 && memcmp(ab, "abs", 3) == 0);
    if (aa >= 0) close(aa);
    close(ac);
    close(als);
    emit("unix_abstract", abs_ok ? "PASS" : "FAIL", abs_ok ? 0 : -1, 0, abs_ok ? "ok" : "fail");

    /* SEQPACKET + SCM_RIGHTS */
    int sp[2];
    if (socketpair(AF_UNIX, SOCK_SEQPACKET, 0, sp) == 0) {
        send(sp[0], "m1", 2, 0);
        send(sp[0], "m2", 2, 0);
        char b1[8] = {0}, b2[8] = {0};
        ssize_t n1 = recv(sp[1], b1, sizeof(b1), 0);
        ssize_t n2 = recv(sp[1], b2, sizeof(b2), 0);
        int pfd[2];
        pipe(pfd);
        write(pfd[1], "fdpass", 6);
        char ctrl[CMSG_SPACE(sizeof(int))] = {0};
        char dummy = 'x';
        struct iovec iov = {&dummy, 1};
        struct msghdr msg = {.msg_iov = &iov, .msg_iovlen = 1, .msg_control = ctrl, .msg_controllen = sizeof(ctrl)};
        struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
        cm->cmsg_level = SOL_SOCKET;
        cm->cmsg_type = SCM_RIGHTS;
        cm->cmsg_len = CMSG_LEN(sizeof(int));
        memcpy(CMSG_DATA(cm), &pfd[0], sizeof(int));
        sendmsg(sp[0], &msg, 0);
        close(pfd[0]);
        char rctrl[CMSG_SPACE(sizeof(int))] = {0};
        char rdum = 0;
        struct iovec riov = {&rdum, 1};
        struct msghdr rmsg = {.msg_iov = &riov, .msg_iovlen = 1, .msg_control = rctrl, .msg_controllen = sizeof(rctrl)};
        recvmsg(sp[1], &rmsg, 0);
        int got_fd = -1;
        for (struct cmsghdr *rcm = CMSG_FIRSTHDR(&rmsg); rcm; rcm = CMSG_NXTHDR(&rmsg, rcm)) {
            if (rcm->cmsg_level == SOL_SOCKET && rcm->cmsg_type == SCM_RIGHTS) {
                memcpy(&got_fd, CMSG_DATA(rcm), sizeof(int));
            }
        }
        char fdbuf[16] = {0};
        ssize_t fdn = (got_fd >= 0) ? read(got_fd, fdbuf, sizeof(fdbuf)) : -1;
        if (got_fd >= 0) close(got_fd);
        close(pfd[1]); close(sp[0]); close(sp[1]);
        int ok = (n1 == 2 && n2 == 2 && memcmp(b1, "m1", 2) == 0 && memcmp(b2, "m2", 2) == 0 &&
                  fdn == 6 && memcmp(fdbuf, "fdpass", 6) == 0);
        emit("unix_seqpacket_scm_rights", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "fail");
    } else {
        emit("unix_seqpacket_scm_rights", "FAIL", -1, errno, "socketpair");
    }
}

static void test_netlink_route_dump(void) {
    int nl = socket(AF_NETLINK, SOCK_RAW, NETLINK_ROUTE);
    if (nl < 0) { emit("netlink_route_dump", "FAIL", -1, errno, "socket"); return; }
    struct sockaddr_nl sa = {.nl_family = AF_NETLINK};
    bind(nl, (struct sockaddr *)&sa, sizeof(sa));

    struct {
        struct nlmsghdr nlh;
        struct ifinfomsg ifm;
    } req = {0};
    req.nlh.nlmsg_len = sizeof(req);
    req.nlh.nlmsg_type = RTM_GETLINK;
    req.nlh.nlmsg_flags = NLM_F_REQUEST | NLM_F_DUMP;
    req.nlh.nlmsg_seq = 1;
    req.ifm.ifi_family = AF_UNSPEC;

    send(nl, &req, sizeof(req), 0);
    char buf[8192];
    int saw_link = 0, saw_done = 0;
    for (int iter = 0; iter < 8 && !saw_done; iter++) {
        ssize_t n = recv(nl, buf, sizeof(buf), 0);
        if (n <= 0) break;
        for (struct nlmsghdr *h = (struct nlmsghdr *)buf; NLMSG_OK(h, (unsigned)n); h = NLMSG_NEXT(h, n)) {
            if (h->nlmsg_type == RTM_NEWLINK) saw_link = 1;
            if (h->nlmsg_type == NLMSG_DONE) { saw_done = 1; break; }
        }
    }
    close(nl);
    int ok = (saw_link && saw_done);
    emit("netlink_route_dump", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "missing_link_or_done");
}

static void test_netns_isolation(void) {
    uint16_t port = 0;
    int ls = tcp4_listen_loopback(&port);
    if (ls < 0) { emit("netns_isolation", "FAIL", -1, errno, "listen"); return; }
    pid_t pid = fork();
    if (pid == 0) {
        if (unshare(CLONE_NEWNET) < 0) _exit(2);
        int cs = socket(AF_INET, SOCK_STREAM, 0);
        struct sockaddr_in sa = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = htons(port)};
        /* Must fail to reach parent's loopback listener (ECONNREFUSED/ENETUNREACH) */
        if (connect(cs, (struct sockaddr *)&sa, sizeof(sa)) == 0) _exit(3);
        close(cs);
        /* Bring lo UP inside the fresh netns, then bind/listen/connect on the same loopback port */
        int ctl = socket(AF_INET, SOCK_DGRAM, 0);
        struct ifreq ifr = {0};
        strcpy(ifr.ifr_name, "lo");
        if (ioctl(ctl, SIOCGIFFLAGS, &ifr) < 0) _exit(4);
        ifr.ifr_flags |= IFF_UP | IFF_RUNNING;
        if (ioctl(ctl, SIOCSIFFLAGS, &ifr) < 0) _exit(5);
        close(ctl);
        int ns_ls = socket(AF_INET, SOCK_STREAM, 0);
        int one = 1;
        setsockopt(ns_ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        if (bind(ns_ls, (struct sockaddr *)&sa, sizeof(sa)) < 0 || listen(ns_ls, 4) < 0) _exit(6);
        int ns_c = tcp4_connect_loopback(port);
        if (ns_c < 0) _exit(7);
        int ns_a = accept(ns_ls, NULL, NULL);
        if (ns_a < 0) _exit(8);
        close(ns_a);
        close(ns_c);
        close(ns_ls);
        _exit(0);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    close(ls);
    int ok = (WIFEXITED(st) && WEXITSTATUS(st) == 0);
    char det[32];
    snprintf(det, sizeof(det), "wstatus=0x%x", st);
    emit("netns_isolation", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
}

static void test_sock_errnos(void) {
    int r_af = socket(9999, SOCK_STREAM, 0);
    int e_af = errno;

    int ls = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in sa = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    bind(ls, (struct sockaddr *)&sa, sizeof(sa));
    socklen_t sl = sizeof(sa);
    getsockname(ls, (struct sockaddr *)&sa, &sl);
    listen(ls, 2);

    int ls2 = socket(AF_INET, SOCK_STREAM, 0);
    errno = 0;
    int r_inuse = bind(ls2, (struct sockaddr *)&sa, sizeof(sa));
    int e_inuse = errno;

    int uc = socket(AF_INET, SOCK_STREAM, 0);
    char b[4];
    errno = 0;
    ssize_t r_nc = send(uc, "a", 1, 0);
    int e_nc = errno;
    errno = 0;
    ssize_t r_inv = recv(uc, b, 0, 0); /* length 0 vs notconn */
    (void)r_inv;

    int c = socket(AF_INET, SOCK_STREAM, 0);
    connect(c, (struct sockaddr *)&sa, sizeof(sa));
    errno = 0;
    int r_isc = connect(c, (struct sockaddr *)&sa, sizeof(sa));
    int e_isc = errno;

    close(c); close(uc); close(ls2); close(ls);
    int ok = (r_af == -1 && e_af == EAFNOSUPPORT &&
              r_inuse == -1 && e_inuse == EADDRINUSE &&
              r_nc == -1 && (e_nc == ENOTCONN || e_nc == EPIPE) &&
              r_isc == -1 && e_isc == EISCONN);
    char det[96];
    snprintf(det, sizeof(det), "af=%d,inuse=%d,nc=%d,isc=%d", e_af, e_inuse, e_nc, e_isc);
    emit("sock_errnos", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
}

static int run_single(void) {
    test_tcp4_loopback_echo();
    test_tcp4_half_close();
    test_tcp4_sockopts();
    test_tcp4_msg_flags();
    test_tcp4_epoll_rdhup();
    test_tcp4_sendfile();
    test_tcp6_loopback_echo();
    test_udp6_loopback();
    test_ipv6_v6only();
    test_udp4_connected_and_msg_trunc();
    test_udp4_reuseport();
    test_udp4_sendmsg_pktinfo();
    test_unix_sockets();
    test_netlink_route_dump();
    test_netns_isolation();
    test_sock_errnos();
    return 0;
}

static int run_two_guest(const char *mode, const char *peer, int port, int bytes) {
    if (strcmp(mode, "server") == 0) {
        int ls = socket(AF_INET, SOCK_STREAM, 0), one = 1;
        setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in sa = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port), .sin_addr.s_addr = INADDR_ANY};
        if (bind(ls, (struct sockaddr *)&sa, sizeof(sa)) < 0 || listen(ls, 4) < 0) {
            emit("two_guest_tcp_stream", "FAIL", -1, errno, "listen"); return 1;
        }
        int us = socket(AF_INET, SOCK_DGRAM, 0);
        struct sockaddr_in usa = {.sin_family = AF_INET, .sin_port = htons((uint16_t)(port + 1)), .sin_addr.s_addr = INADDR_ANY};
        bind(us, (struct sockaddr *)&usa, sizeof(usa));

        printf("NETDIFF_SERVER_READY\n"); fflush(stdout);
        int c = accept(ls, NULL, NULL);
        if (c < 0) { emit("two_guest_tcp_stream", "FAIL", -1, errno, "accept"); return 1; }
        uint8_t buf[16384];
        int got = 0;
        uint32_t sum = 0;
        while (got < bytes) {
            ssize_t r = read(c, buf, sizeof(buf));
            if (r <= 0) break;
            for (ssize_t i = 0; i < r; i++) sum += buf[i];
            got += (int)r;
        }
        write(c, &sum, sizeof(sum));
        close(c); close(ls);
        emit("two_guest_tcp_stream", got == bytes ? "PASS" : "FAIL", got == bytes ? 0 : -1, 0, "server");

        /* Receive UDP burst up to 2s idle */
        int u_cnt = 0;
        struct sockaddr_in upeer = {0};
        socklen_t upl = sizeof(upeer);
        struct pollfd pfd = {.fd = us, .events = POLLIN};
        while (poll(&pfd, 1, 2000) > 0) {
            char ub[1500];
            ssize_t un = recvfrom(us, ub, sizeof(ub), 0, (struct sockaddr *)&upeer, &upl);
            if (un > 0) u_cnt++;
            if (u_cnt >= 32) break;
        }
        if (u_cnt > 0 && upeer.sin_family == AF_INET) {
            sendto(us, &u_cnt, sizeof(u_cnt), 0, (struct sockaddr *)&upeer, upl);
        }
        close(us);
        emit("two_guest_udp_burst", u_cnt >= 24 ? "PASS" : "FAIL", u_cnt >= 24 ? 0 : -1, 0, "server");
        return 0;
    } else {
        int s = socket(AF_INET, SOCK_STREAM, 0);
        struct sockaddr_in sa = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port)};
        inet_pton(AF_INET, peer, &sa.sin_addr);
        int connected = 0;
        for (int i = 0; i < 60; i++) {
            if (connect(s, (struct sockaddr *)&sa, sizeof(sa)) == 0) { connected = 1; break; }
            usleep(100000);
        }
        if (!connected) { emit("two_guest_tcp_stream", "FAIL", -1, errno, "connect"); return 1; }
        uint8_t buf[16384];
        for (size_t i = 0; i < sizeof(buf); i++) buf[i] = (uint8_t)((i * 7 + 3) & 0xff);
        int left = bytes;
        uint32_t want = 0;
        while (left > 0) {
            int n = left > (int)sizeof(buf) ? (int)sizeof(buf) : left;
            ssize_t w = write(s, buf, (size_t)n);
            if (w <= 0) break;
            for (ssize_t i = 0; i < w; i++) want += buf[i];
            left -= (int)w;
        }
        uint32_t got_sum = 0;
        ssize_t ack = read(s, &got_sum, sizeof(got_sum));
        close(s);
        int tok = (left == 0 && ack == sizeof(got_sum) && got_sum == want);
        char det[64];
        snprintf(det, sizeof(det), "left=%d,want=%u,got=%u", left, want, got_sum);
        emit("two_guest_tcp_stream", tok ? "PASS" : "FAIL", tok ? 0 : -1, 0, det);

        int us = socket(AF_INET, SOCK_DGRAM, 0);
        struct sockaddr_in usa = {.sin_family = AF_INET, .sin_port = htons((uint16_t)(port + 1)), .sin_addr = sa.sin_addr};
        char pkt[1024];
        memset(pkt, 0x5a, sizeof(pkt));
        for (int i = 0; i < 32; i++) {
            sendto(us, pkt, sizeof(pkt), 0, (struct sockaddr *)&usa, sizeof(usa));
            usleep(2000);
        }
        int srv_cnt = 0;
        struct pollfd pfd = {.fd = us, .events = POLLIN};
        if (poll(&pfd, 1, 3000) > 0) {
            recvfrom(us, &srv_cnt, sizeof(srv_cnt), 0, NULL, NULL);
        }
        close(us);
        int uok = (srv_cnt >= 24);
        snprintf(det, sizeof(det), "srv_cnt=%d/32", srv_cnt);
        emit("two_guest_udp_burst", uok ? "PASS" : "FAIL", uok ? 0 : -1, 0, det);
        return (tok && uok) ? 0 : 1;
    }
}

int main(int argc, char **argv) {
    const char *mode = "single";
    const char *peer = "192.0.2.1";
    int port = 5001;
    int bytes = 512 * 1024;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
        else if (strcmp(argv[i], "--peer") == 0 && i + 1 < argc) peer = argv[++i];
        else if (strcmp(argv[i], "--port") == 0 && i + 1 < argc) port = atoi(argv[++i]);
        else if (strcmp(argv[i], "--bytes") == 0 && i + 1 < argc) bytes = atoi(argv[++i]);
    }
    if (strcmp(mode, "single") == 0) return run_single();
    return run_two_guest(mode, peer, port, bytes);
}
