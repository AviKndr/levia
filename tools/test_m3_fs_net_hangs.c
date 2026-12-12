#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <net/if.h>
#include <linux/if_link.h>
#include <linux/netlink.h>
#include <linux/rtnetlink.h>
#include <linux/userfaultfd.h>
#include <pthread.h>
#include <signal.h>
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
#include <sys/wait.h>
#include <unistd.h>

#ifndef __NR_renameat2
#define __NR_renameat2 276
#endif
#ifndef __NR_userfaultfd
#define __NR_userfaultfd 282
#endif
#ifndef __NR_openat2
#define __NR_openat2 437
#endif
#ifndef RENAME_EXCHANGE
#define RENAME_EXCHANGE 2
#endif
#ifndef RESOLVE_BENEATH
#define RESOLVE_BENEATH 0x08ULL
#define RESOLVE_IN_ROOT 0x10ULL
#endif
#ifndef LOOP_SET_FD
#define LOOP_SET_FD      0x4C00
#define LOOP_CLR_FD      0x4C01
#define LOOP_CTL_GET_FREE 0x4C82
#endif
#ifndef BLKROSET
#define BLKROSET 0x125D
#endif

struct open_how_k {
    uint64_t flags;
    uint64_t mode;
    uint64_t resolve;
};

struct drm_create_dumb_k {
    uint32_t height, width, bpp, flags;
    uint32_t handle, pitch;
    uint64_t size;
};

struct drm_map_dumb_k {
    uint32_t handle, pad;
    uint64_t offset;
};

struct drm_fb_cmd_k {
    uint32_t fb_id, width, height, pitch, bpp, depth, handle;
};

static int g_fail = 0;

static void report_case(const char *name, int ok, const char *detail) {
    printf("M3_CASE %s %s detail=%s\n", name, ok ? "PASS" : "FAIL", detail ? detail : "");
    fflush(stdout);
    if (!ok) {
        g_fail = 1;
    }
}

static void test_a4_rename_cycle(void) {
    int ok = 1;
    char detail[256] = "ok";

    const char *bases[2] = {"/tmp/m3_cyc_tmp", "/mnt_ext4/m3_cyc_ext4"};
    for (int bi = 0; bi < 2; bi++) {
        struct stat st;
        if (bi == 1 && stat("/mnt_ext4", &st) != 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "missing /mnt_ext4");
            break;
        }
        char p[128], c[128], gc[128], dst1[160], dst2[160];
        mkdir(bases[bi], 0755);
        snprintf(p, sizeof(p), "%s/p", bases[bi]);
        snprintf(c, sizeof(c), "%s/p/c", bases[bi]);
        snprintf(gc, sizeof(gc), "%s/p/c/gc", bases[bi]);
        snprintf(dst1, sizeof(dst1), "%s/p/c/gc/sub", bases[bi]);
        snprintf(dst2, sizeof(dst2), "%s/p/c/gc/swap", bases[bi]);
        mkdir(p, 0755);
        mkdir(c, 0755);
        mkdir(gc, 0755);

        errno = 0;
        if (rename(p, dst1) == 0 || errno != EINVAL) {
            ok = 0;
            snprintf(detail, sizeof(detail), "base=%s rename_self errno=%d", bases[bi], errno);
            break;
        }
        mkdir(dst2, 0755);
        errno = 0;
        if (syscall(__NR_renameat2, AT_FDCWD, p, AT_FDCWD, dst2, RENAME_EXCHANGE) == 0 || errno != EINVAL) {
            ok = 0;
            snprintf(detail, sizeof(detail), "base=%s rename_exchange errno=%d", bases[bi], errno);
            break;
        }
    }
    report_case("a4_rename_cycle", ok, detail);
}

static void test_a4_mount_ebusy_and_openat2_magic(void) {
    int ok = 1;
    char detail[256] = "ok";
    const char *mp = "/tmp/m3_mp";
    mkdir(mp, 0755);
    if (mount("tmpfs", mp, "tmpfs", 0, NULL) != 0) {
        ok = 0;
        snprintf(detail, sizeof(detail), "mount failed errno=%d", errno);
        report_case("a4_mount_ebusy_and_openat2_magic", ok, detail);
        return;
    }
    if (rmdir(mp) == 0 || errno != EBUSY) {
        ok = 0;
        snprintf(detail, sizeof(detail), "rmdir active mp errno=%d", errno);
    } else if (rename(mp, "/tmp/m3_mp_renamed") == 0 || errno != EBUSY) {
        ok = 0;
        snprintf(detail, sizeof(detail), "rename active mp errno=%d", errno);
    }
    umount(mp);

    if (ok) {
        int proc_dfd = open("/proc/self", O_RDONLY | O_DIRECTORY);
        if (proc_dfd < 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "open /proc/self failed errno=%d", errno);
        } else {
            struct open_how_k how = { .flags = O_RDONLY | O_DIRECTORY, .mode = 0, .resolve = RESOLVE_BENEATH };
            errno = 0;
            long fd1 = syscall(__NR_openat2, proc_dfd, "root", &how, sizeof(how));
            if (fd1 >= 0 || errno != EXDEV) {
                if (fd1 >= 0) close((int)fd1);
                ok = 0;
                snprintf(detail, sizeof(detail), "openat2 BENEATH root fd=%ld errno=%d", fd1, errno);
            }
            if (ok) {
                how.resolve = RESOLVE_IN_ROOT;
                errno = 0;
                long fd2 = syscall(__NR_openat2, proc_dfd, "root", &how, sizeof(how));
                if (fd2 >= 0 || errno != EXDEV) {
                    if (fd2 >= 0) close((int)fd2);
                    ok = 0;
                    snprintf(detail, sizeof(detail), "openat2 IN_ROOT root fd=%ld errno=%d", fd2, errno);
                }
            }
            close(proc_dfd);
        }
    }
    report_case("a4_mount_ebusy_and_openat2_magic", ok, detail);
}

static void test_a4_ext4_efbig_and_loop_blkroset(void) {
    int ok = 1;
    char detail[256] = "ok";

    int fd = open("/mnt_ext4/m3_efbig", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd < 0) {
        ok = 0;
        snprintf(detail, sizeof(detail), "open ext4 file errno=%d", errno);
    } else {
        char ch = 'A';
        errno = 0;
        ssize_t w1 = pwrite(fd, &ch, 1, 0x07ffffff0000LL);
        if (w1 >= 0 || errno != EFBIG) {
            ok = 0;
            snprintf(detail, sizeof(detail), "pwrite huge w=%zd errno=%d", w1, errno);
        } else {
            ssize_t w2 = pwrite(fd, &ch, 1, 0);
            if (w2 != 1) {
                ok = 0;
                snprintf(detail, sizeof(detail), "ext4 broken after EFBIG w2=%zd errno=%d", w2, errno);
            }
        }
        close(fd);
    }

    if (ok) {
        int bfd = open("/tmp/m3_loop_backing", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (bfd >= 0) {
            uint8_t z[4096];
            memset(z, 0x5a, sizeof(z));
            if (write(bfd, z, sizeof(z)) != sizeof(z)) {
                ok = 0;
                snprintf(detail, sizeof(detail), "write backing failed");
            }
            close(bfd);
        }
        int ctl = open("/dev/loop-control", O_RDWR);
        int lnum = (ctl >= 0) ? ioctl(ctl, LOOP_CTL_GET_FREE) : 0;
        if (ctl >= 0) close(ctl);
        char lpath[64];
        snprintf(lpath, sizeof(lpath), "/dev/loop%d", lnum >= 0 ? lnum : 0);
        int lfd = open(lpath, O_RDWR);
        int ro_bfd = open("/tmp/m3_loop_backing", O_RDONLY);
        if (lfd < 0 || ro_bfd < 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "open loop %s=%d ro_bfd=%d errno=%d", lpath, lfd, ro_bfd, errno);
        } else if (ioctl(lfd, LOOP_SET_FD, ro_bfd) != 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "LOOP_SET_FD errno=%d", errno);
        } else {
            char b = 1;
            errno = 0;
            if (pwrite(lfd, &b, 1, 0) >= 0 || (errno != EROFS && errno != EACCES)) {
                ok = 0;
                snprintf(detail, sizeof(detail), "ro backing write allowed errno=%d", errno);
            }
            if (ok) {
                pid_t pid = fork();
                if (pid == 0) {
                    if (setgid(65534) != 0 || setuid(65534) != 0) _exit(99);
                    int one = 1;
                    errno = 0;
                    int r = ioctl(lfd, BLKROSET, &one);
                    _exit((r == -1 && errno == EPERM) ? 0 : 10 + errno);
                }
                int st = 0;
                waitpid(pid, &st, 0);
                if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                    ok = 0;
                    snprintf(detail, sizeof(detail), "unpriv BLKROSET status=%d", WEXITSTATUS(st));
                }
            }
            ioctl(lfd, LOOP_CLR_FD, 0);
        }
        if (ro_bfd >= 0) close(ro_bfd);
        if (lfd >= 0) close(lfd);
    }
    report_case("a4_ext4_efbig_and_loop_blkroset", ok, detail);
}

static int read_sysctl_int(const char *path, int *out) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    char buf[32];
    ssize_t n = read(fd, buf, sizeof(buf) - 1);
    close(fd);
    if (n <= 0) return -1;
    buf[n] = '\0';
    *out = atoi(buf);
    return 0;
}

static int bind_reuseport_port(int sock_type, uint16_t port) {
    int s = socket(AF_INET, sock_type, 0);
    if (s < 0) return -errno;
    int one = 1;
    setsockopt(s, SOL_SOCKET, SO_REUSEPORT, &one, sizeof(one));
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sa.sin_port = htons(port);
    if (bind(s, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        int e = errno;
        close(s);
        return -e;
    }
    return s;
}

static void test_a51_sysctl_redirects_and_reuseport_euid(void) {
    int ok = 1;
    char detail[256] = "ok";
    int v4 = -1, v6 = -1;
    if (read_sysctl_int("/proc/sys/net/ipv4/conf/all/accept_redirects", &v4) != 0 || v4 != 0) {
        ok = 0;
        snprintf(detail, sizeof(detail), "v4 accept_redirects=%d", v4);
    } else if (read_sysctl_int("/proc/sys/net/ipv6/conf/all/accept_redirects", &v6) != 0 || v6 != 0) {
        ok = 0;
        snprintf(detail, sizeof(detail), "v6 accept_redirects=%d", v6);
    }

    if (ok) {
        int t1 = bind_reuseport_port(SOCK_STREAM, 14567);
        int t2 = bind_reuseport_port(SOCK_STREAM, 14567);
        int u1 = bind_reuseport_port(SOCK_DGRAM, 14568);
        int u2 = bind_reuseport_port(SOCK_DGRAM, 14568);
        if (t1 < 0 || t2 < 0 || u1 < 0 || u2 < 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "same-uid reuseport bind failed t=(%d,%d) u=(%d,%d)", t1, t2, u1, u2);
        } else {
            pid_t pid = fork();
            if (pid == 0) {
                if (setgid(1000) != 0 || setuid(1000) != 0) _exit(99);
                int rt = bind_reuseport_port(SOCK_STREAM, 14567);
                int ru = bind_reuseport_port(SOCK_DGRAM, 14568);
                if (rt >= 0) close(rt);
                if (ru >= 0) close(ru);
                _exit((rt == -EADDRINUSE && ru == -EADDRINUSE) ? 0 : 12);
            }
            int st = 0;
            waitpid(pid, &st, 0);
            if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                ok = 0;
                snprintf(detail, sizeof(detail), "cross-uid reuseport allowed status=%d", WEXITSTATUS(st));
            }
        }
        if (t1 >= 0) close(t1);
        if (t2 >= 0) close(t2);
        if (u1 >= 0) close(u1);
        if (u2 >= 0) close(u2);
    }
    report_case("a51_sysctl_redirects_and_reuseport_euid", ok, detail);
}

static int send_fd_over(int sock, int fd_to_send) {
    char buf = 'x';
    struct iovec iov = { .iov_base = &buf, .iov_len = 1 };
    char cbuf[CMSG_SPACE(sizeof(int))];
    memset(cbuf, 0, sizeof(cbuf));
    struct msghdr msg = {0};
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = cbuf;
    msg.msg_controllen = sizeof(cbuf);
    struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
    cmsg->cmsg_level = SOL_SOCKET;
    cmsg->cmsg_type = SCM_RIGHTS;
    cmsg->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(cmsg), &fd_to_send, sizeof(int));
    return sendmsg(sock, &msg, 0) == 1 ? 0 : -errno;
}

static void add_nl_attr(struct nlmsghdr *nlh, size_t maxlen, int type, const void *data, size_t dlen) {
    size_t len = RTA_LENGTH(dlen);
    size_t cur = NLMSG_ALIGN(nlh->nlmsg_len);
    if (cur + len > maxlen) return;
    struct rtattr *rta = (struct rtattr *)((uint8_t *)nlh + cur);
    rta->rta_type = type;
    rta->rta_len = len;
    if (dlen && data) memcpy(RTA_DATA(rta), data, dlen);
    nlh->nlmsg_len = cur + RTA_ALIGN(len);
}

static int nl_talk_err(int nlsock, struct nlmsghdr *nlh) {
    struct sockaddr_nl dst = { .nl_family = AF_NETLINK };
    if (sendto(nlsock, nlh, nlh->nlmsg_len, 0, (struct sockaddr *)&dst, sizeof(dst)) < 0) {
        return -errno;
    }
    uint8_t buf[1024];
    ssize_t n = recv(nlsock, buf, sizeof(buf), 0);
    if (n < (ssize_t)sizeof(struct nlmsghdr)) return -EIO;
    struct nlmsghdr *rep = (struct nlmsghdr *)buf;
    if (rep->nlmsg_type == NLMSG_ERROR && n >= (ssize_t)(sizeof(struct nlmsghdr) + sizeof(struct nlmsgerr))) {
        struct nlmsgerr *ne = (struct nlmsgerr *)NLMSG_DATA(rep);
        return ne->error;
    }
    return 0;
}

static void test_a51_unix_scm_rights_deep_chain_and_bridge_loop(void) {
    int ok = 1;
    char detail[256] = "ok";

    // Build a 300-deep AF_UNIX SCM_RIGHTS chain and close the single head FD.
    int head = -1;
    int prev[2] = {-1, -1};
    for (int i = 0; i < 300; i++) {
        int cur[2];
        if (socketpair(AF_UNIX, SOCK_STREAM, 0, cur) != 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "socketpair i=%d errno=%d", i, errno);
            break;
        }
        if (i == 0) {
            head = cur[0];
        } else {
            if (send_fd_over(cur[1], prev[0]) != 0) {
                ok = 0;
                snprintf(detail, sizeof(detail), "sendmsg i=%d errno=%d", i, errno);
                close(cur[0]);
                close(cur[1]);
                break;
            }
            close(prev[0]);
            close(prev[1]);
            close(cur[1]);
            prev[0] = cur[0];
            prev[1] = -1;
            continue;
        }
        prev[0] = cur[0];
        prev[1] = cur[1];
    }
    if (prev[0] >= 0 && prev[0] != head) close(prev[0]);
    if (prev[1] >= 0) close(prev[1]);
    if (head >= 0) close(head);

    if (ok) {
        int nls = socket(AF_NETLINK, SOCK_RAW, NETLINK_ROUTE);
        if (nls < 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "netlink socket errno=%d", errno);
        } else {
            struct sockaddr_nl sa = { .nl_family = AF_NETLINK };
            bind(nls, (struct sockaddr *)&sa, sizeof(sa));

            uint8_t reqbuf[512];
            memset(reqbuf, 0, sizeof(reqbuf));
            struct nlmsghdr *nlh = (struct nlmsghdr *)reqbuf;
            nlh->nlmsg_len = NLMSG_LENGTH(sizeof(struct ifinfomsg));
            nlh->nlmsg_type = RTM_NEWLINK;
            nlh->nlmsg_flags = NLM_F_REQUEST | NLM_F_ACK | NLM_F_CREATE | NLM_F_EXCL;
            nlh->nlmsg_seq = 1;
            struct ifinfomsg *ifi = (struct ifinfomsg *)NLMSG_DATA(nlh);
            ifi->ifi_family = AF_UNSPEC;
            add_nl_attr(nlh, sizeof(reqbuf), IFLA_IFNAME, "m3br0", 6);
            size_t nest_off = NLMSG_ALIGN(nlh->nlmsg_len);
            add_nl_attr(nlh, sizeof(reqbuf), IFLA_LINKINFO, NULL, 0);
            add_nl_attr(nlh, sizeof(reqbuf), IFLA_INFO_KIND, "bridge", 7);
            struct rtattr *li = (struct rtattr *)(reqbuf + nest_off);
            li->rta_len = nlh->nlmsg_len - nest_off;
            int cr = nl_talk_err(nls, nlh);

            uint32_t br_idx = if_nametoindex("m3br0");
            if (cr != 0 || br_idx == 0) {
                ok = 0;
                snprintf(detail, sizeof(detail), "create m3br0 cr=%d idx=%u", cr, br_idx);
            } else {
                memset(reqbuf, 0, sizeof(reqbuf));
                nlh->nlmsg_len = NLMSG_LENGTH(sizeof(struct ifinfomsg));
                nlh->nlmsg_type = RTM_SETLINK;
                nlh->nlmsg_flags = NLM_F_REQUEST | NLM_F_ACK;
                nlh->nlmsg_seq = 2;
                ifi = (struct ifinfomsg *)NLMSG_DATA(nlh);
                ifi->ifi_index = (int)br_idx;
                int midx = (int)br_idx;
                add_nl_attr(nlh, sizeof(reqbuf), IFLA_MASTER, &midx, sizeof(midx));
                int sr = nl_talk_err(nls, nlh);
                if (sr != -ELOOP && sr != -EINVAL) {
                    ok = 0;
                    snprintf(detail, sizeof(detail), "self-enslave bridge rc=%d", sr);
                }
            }
            close(nls);
        }
    }
    report_case("a51_unix_scm_rights_deep_chain_and_bridge_loop", ok, detail);
}

static int recv_fd_over(int sock) {
    char buf = 0;
    struct iovec iov = { .iov_base = &buf, .iov_len = 1 };
    char cbuf[CMSG_SPACE(sizeof(int))];
    memset(cbuf, 0, sizeof(cbuf));
    struct msghdr msg = {0};
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = cbuf;
    msg.msg_controllen = sizeof(cbuf);
    if (recvmsg(sock, &msg, 0) != 1) return -errno;
    struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
    if (!cmsg || cmsg->cmsg_level != SOL_SOCKET || cmsg->cmsg_type != SCM_RIGHTS) return -EIO;
    int fd = -1;
    memcpy(&fd, CMSG_DATA(cmsg), sizeof(int));
    return fd;
}

static int run_uffd_kill_test(int use_el1) {
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return -errno;
    pid_t pid = fork();
    if (pid < 0) {
        int e = errno;
        close(sv[0]);
        close(sv[1]);
        return -e;
    }
    if (pid == 0) {
        close(sv[0]);
        int uffd = (int)syscall(__NR_userfaultfd, 0);
        if (uffd < 0) _exit(10);
        struct uffdio_api api = { .api = UFFD_API, .features = 0 };
        if (ioctl(uffd, UFFDIO_API, &api) != 0) _exit(11);
        void *pg = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (pg == MAP_FAILED) _exit(12);
        struct uffdio_register reg = {
            .range = { .start = (uint64_t)pg, .len = 4096 },
            .mode = UFFDIO_REGISTER_MODE_MISSING
        };
        if (ioctl(uffd, UFFDIO_REGISTER, &reg) != 0) _exit(13);
        if (send_fd_over(sv[1], uffd) != 0) _exit(14);
        close(uffd);
        close(sv[1]);
        if (use_el1) {
            int zfd = open("/dev/zero", O_RDONLY);
            if (zfd >= 0) {
                ssize_t r = read(zfd, pg, 4096);
                (void)r;
                close(zfd);
            }
        } else {
            volatile char *c = (volatile char *)pg;
            *c = 1;
        }
        _exit(0);
    }
    close(sv[1]);
    int uffd = recv_fd_over(sv[0]);
    close(sv[0]);
    if (uffd < 0) {
        kill(pid, SIGKILL);
        waitpid(pid, NULL, 0);
        return uffd;
    }
    struct uffd_msg msg;
    ssize_t rn = read(uffd, &msg, sizeof(msg));
    (void)rn;
    kill(pid, SIGKILL);
    int st = 0;
    int reaped = 0;
    for (int i = 0; i < 100; i++) {
        pid_t w = waitpid(pid, &st, WNOHANG);
        if (w == pid) {
            reaped = 1;
            break;
        }
        usleep(10000);
    }
    close(uffd);
    if (!reaped) {
        return -ETIMEDOUT;
    }
    return WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL ? 0 : -EIO;
}

static void test_a52_uffd_sigkill_and_rlimit_nproc(void) {
    int ok = 1;
    char detail[256] = "ok";

    int r0 = run_uffd_kill_test(0);
    int r1 = run_uffd_kill_test(1);
    if (r0 != 0 || r1 != 0) {
        ok = 0;
        snprintf(detail, sizeof(detail), "uffd_kill el0=%d el1=%d", r0, r1);
    }

    if (ok) {
        pid_t pid = fork();
        if (pid == 0) {
            if (setgid(2000) != 0 || setuid(2000) != 0) _exit(99);
            struct rlimit rl = { .rlim_cur = 2, .rlim_max = 2 };
            if (setrlimit(RLIMIT_NPROC, &rl) != 0) _exit(98);
            int saw_eagain = 0;
            pid_t kids[8];
            int nk = 0;
            for (int i = 0; i < 8; i++) {
                pid_t k = fork();
                if (k == 0) {
                    sleep(2);
                    _exit(0);
                }
                if (k < 0 && errno == EAGAIN) {
                    saw_eagain = 1;
                    break;
                }
                if (k > 0) kids[nk++] = k;
            }
            for (int i = 0; i < nk; i++) {
                kill(kids[i], SIGKILL);
                waitpid(kids[i], NULL, 0);
            }
            _exit(saw_eagain ? 0 : 15);
        }
        int st = 0;
        waitpid(pid, &st, 0);
        if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "RLIMIT_NPROC exit=%d", WEXITSTATUS(st));
        }
    }

    report_case("a52_uffd_sigkill_and_rlimit_nproc", ok, detail);
}

#define K_DRM_CREATE_DUMB 0xC02064B2UL
#define K_DRM_MAP_DUMB 0xC01064B3UL
#define K_DRM_DESTROY_DUMB 0xC00464B4UL
#define K_DRM_ADDFB 0xC01C64AEUL
#define K_DRM_RMFB 0xC00464AFUL

/* GEM (PLAN A1.1 "DRM GEM client scoping" and A5.2.3 "mmap_index lock order"):
 *  1. a second open file of card0 may not mmap another client's dumb-buffer
 *     offset (Linux drm_gem_mmap_obj -> drm_vma_node_is_allowed: EACCES);
 *  2. the owner can map and write it;
 *  3. destroying the handle while a framebuffer and a mapping still hold the
 *     object, then RMFB, munmap and close, from two processes at once, must
 *     not hang (the run is under alarm()). Requires a virtio-gpu device. */
static int gem_cycle(int iters, char *why, size_t wsz) {
    for (int i = 0; i < iters; i++) {
        int dfd = open("/dev/dri/card0", O_RDWR | O_CLOEXEC);
        if (dfd < 0) { snprintf(why, wsz, "open card0:%d", errno); return 0; }
        struct drm_create_dumb_k cd = { .height = 64, .width = 64, .bpp = 32 };
        if (ioctl(dfd, K_DRM_CREATE_DUMB, &cd) != 0) { snprintf(why, wsz, "CREATE_DUMB:%d", errno); close(dfd); return 0; }
        struct drm_map_dumb_k md = { .handle = cd.handle };
        if (ioctl(dfd, K_DRM_MAP_DUMB, &md) != 0) { snprintf(why, wsz, "MAP_DUMB:%d", errno); close(dfd); return 0; }
        void *p = mmap(NULL, cd.size, PROT_READ | PROT_WRITE, MAP_SHARED, dfd, (off_t)md.offset);
        if (p == MAP_FAILED) { snprintf(why, wsz, "owner mmap:%d", errno); close(dfd); return 0; }
        memset(p, 0x5a, cd.size);
        struct drm_fb_cmd_k fb = { .width = 64, .height = 64, .pitch = cd.pitch, .bpp = 32, .depth = 24, .handle = cd.handle };
        if (ioctl(dfd, K_DRM_ADDFB, &fb) != 0) { snprintf(why, wsz, "ADDFB:%d", errno); munmap(p, cd.size); close(dfd); return 0; }
        uint32_t h = cd.handle;
        if (ioctl(dfd, K_DRM_DESTROY_DUMB, &h) != 0) { snprintf(why, wsz, "DESTROY_DUMB:%d", errno); munmap(p, cd.size); close(dfd); return 0; }
        if (((volatile uint8_t *)p)[cd.size - 1] != 0x5a) { snprintf(why, wsz, "mapping lost data after DESTROY"); munmap(p, cd.size); close(dfd); return 0; }
        uint32_t fid = fb.fb_id;
        if (ioctl(dfd, K_DRM_RMFB, &fid) != 0) { snprintf(why, wsz, "RMFB:%d", errno); munmap(p, cd.size); close(dfd); return 0; }
        munmap(p, cd.size);
        close(dfd);
    }
    return 1;
}

static void test_a52_drm_gem_scoping_and_lock_order(void) {
    char detail[256] = "ok";
    int ok = 1;
    int a = open("/dev/dri/card0", O_RDWR | O_CLOEXEC);
    if (a < 0) {
        snprintf(detail, sizeof(detail), "open /dev/dri/card0:%d (needs -device virtio-gpu-pci)", errno);
        report_case("a52_drm_gem_scoping_and_lock_order", 0, detail);
        return;
    }
    int b = open("/dev/dri/card0", O_RDWR | O_CLOEXEC);
    struct drm_create_dumb_k cd = { .height = 64, .width = 64, .bpp = 32 };
    struct drm_map_dumb_k md = { 0 };
    if (b < 0 || ioctl(a, K_DRM_CREATE_DUMB, &cd) != 0) {
        ok = 0;
        snprintf(detail, sizeof(detail), "setup b=%d create:%d", b, errno);
    } else {
        md.handle = cd.handle;
        if (ioctl(a, K_DRM_MAP_DUMB, &md) != 0) {
            ok = 0;
            snprintf(detail, sizeof(detail), "MAP_DUMB:%d", errno);
        } else {
            errno = 0;
            void *stolen = mmap(NULL, cd.size, PROT_READ, MAP_SHARED, b, (off_t)md.offset);
            int e = errno;
            if (stolen != MAP_FAILED) {
                munmap(stolen, cd.size);
                ok = 0;
                snprintf(detail, sizeof(detail), "client B mapped client A's GEM object at offset %#llx",
                         (unsigned long long)md.offset);
            } else if (e != EACCES) {
                ok = 0;
                snprintf(detail, sizeof(detail), "cross-client mmap errno %d, want EACCES", e);
            }
        }
        uint32_t h = cd.handle;
        ioctl(a, K_DRM_DESTROY_DUMB, &h);
    }
    if (b >= 0) close(b);
    close(a);

    if (ok) {
        pid_t kids[2];
        for (int k = 0; k < 2; k++) {
            kids[k] = fork();
            if (kids[k] == 0) {
                alarm(30);
                char why[128] = "";
                int r = gem_cycle(100, why, sizeof(why));
                if (!r) fprintf(stderr, "gem_cycle: %s\n", why);
                _exit(r ? 0 : 1);
            }
        }
        for (int k = 0; k < 2; k++) {
            int st = 0;
            waitpid(kids[k], &st, 0);
            if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                ok = 0;
                snprintf(detail, sizeof(detail), "GEM destroy/RMFB/munmap cycle %d: %s", k,
                         WIFSIGNALED(st) ? (WTERMSIG(st) == SIGALRM ? "hung (alarm)" : "killed") : "failed");
            }
        }
        if (ok) snprintf(detail, sizeof(detail), "cross-client mmap EACCES; 2x100 destroy-while-mapped cycles clean");
    }
    report_case("a52_drm_gem_scoping_and_lock_order", ok, detail);
}

int main(void) {
    test_a4_rename_cycle();
    test_a4_mount_ebusy_and_openat2_magic();
    test_a4_ext4_efbig_and_loop_blkroset();
    test_a51_sysctl_redirects_and_reuseport_euid();
    test_a51_unix_scm_rights_deep_chain_and_bridge_loop();
    test_a52_uffd_sigkill_and_rlimit_nproc();
    test_a52_drm_gem_scoping_and_lock_order();
    return g_fail ? 1 : 0;
}
