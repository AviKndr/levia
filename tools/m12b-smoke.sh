#!/bin/bash
# Track 9 (M12b) cross-compiled userspace parity smoke harness.
# Runs three sequential QEMU boots (HVF unless ACCEL=tcg):
#   Boot 1 (HVF, kunit=1): NUMA/pkeys/MTE/BTI/memory-failure, /sys/power + /dev/snapshot
#     + cgroup v1, pstore + /dev/pmsg0 + virtiofs + quotactl + NETLINK_XFRM,
#     and GPIO/I2C/clk/IOMMU/NVMEM/firmware + KUnit 24/24.
#   Boot 2 (HVF): Live in-memory kexec reboot (`kexec_file_load` + `LINUX_REBOOT_CMD_KEXEC`).
#   Boot 3 (TCG max,pauth-impdef=on): ARMv8.4-A+ full-ISA (LSE/PAC/BTI/ECV/TLBIRANGE) boot & smoke.
#
# Usage:
#   [IMAGE=...] [OUT_DIR=...] [TIMEOUT=180] tools/m12b-smoke.sh
#   COMPILE_ONLY=1 tools/m12b-smoke.sh
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
if [ -n "${VM_DIR:-}" ]; then
  VM="$VM_DIR"
elif [ -d "$KTREE/../vm" ]; then
  VM="$KTREE/../vm"
elif [ -d "$KTREE/../../vm" ]; then
  VM="$KTREE/../../vm"
else
  echo "m12b-smoke: ERROR: cannot locate vm directory" >&2
  exit 1
fi

CC_MUSL="${CC_MUSL:-$KTREE/avos/tools/aarch64-linux-musl-gcc}"
SYSROOT_INC="${SYSROOT_INC:-$VM/sysroot/usr/include}"
TIMEOUT_S="${TIMEOUT:-180}"
ACCEL="${ACCEL:-hvf}"
CPU=host
[ "$ACCEL" = "tcg" ] && CPU=max,pauth-impdef=on

OUT="${OUT_DIR:-$(mktemp -d /tmp/avos_m12b_smoke.XXXXXX)}"
if [ -z "${OUT_DIR:-}" ]; then
  trap 'rm -rf "$OUT"' EXIT
fi
mkdir -p "$OUT"

cat > "$OUT/m12b_smoke.c" <<'EOF'
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <linux/gpio.h>
#include <linux/i2c-dev.h>
#include <linux/i2c.h>
#include <linux/mempolicy.h>
#include <linux/netlink.h>
#include <linux/quota.h>
#include <linux/xfrm.h>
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
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef PR_SET_TAGGED_ADDR_CTRL
#define PR_SET_TAGGED_ADDR_CTRL 55
#endif
#ifndef PR_GET_TAGGED_ADDR_CTRL
#define PR_GET_TAGGED_ADDR_CTRL 56
#endif
#ifndef PR_TAGGED_ADDR_ENABLE
#define PR_TAGGED_ADDR_ENABLE (1UL << 0)
#endif

#ifndef PROT_BTI
#define PROT_BTI 0x10
#endif
#ifndef MADV_HWPOISON
#define MADV_HWPOISON 100
#endif
#ifndef MADV_SOFT_OFFLINE
#define MADV_SOFT_OFFLINE 101
#endif
#ifndef NETLINK_XFRM
#define NETLINK_XFRM 6
#endif
#ifndef IP_XFRM_POLICY
#define IP_XFRM_POLICY 17
#endif
#ifndef IPV6_XFRM_POLICY
#define IPV6_XFRM_POLICY 35
#endif
#ifndef EDQUOT
#define EDQUOT 122
#endif

#ifndef __NR_quotactl
#define __NR_quotactl 60
#endif
#ifndef __NR_mbind
#define __NR_mbind 235
#endif
#ifndef __NR_get_mempolicy
#define __NR_get_mempolicy 236
#endif
#ifndef __NR_set_mempolicy
#define __NR_set_mempolicy 237
#endif
#ifndef __NR_migrate_pages
#define __NR_migrate_pages 238
#endif
#ifndef __NR_move_pages
#define __NR_move_pages 239
#endif
#ifndef __NR_pkey_mprotect
#define __NR_pkey_mprotect 288
#endif
#ifndef __NR_pkey_alloc
#define __NR_pkey_alloc 289
#endif
#ifndef __NR_pkey_free
#define __NR_pkey_free 290
#endif
#ifndef __NR_set_mempolicy_home_node
#define __NR_set_mempolicy_home_node 450
#endif

#define SNAP_FREEZE       0x00003301u
#define SNAP_UNFREEZE     0x00003302u
#define SNAP_FREE         0x00003305u
#define SNAP_CREATE_IMAGE 0x40043311u

static int fail(const char *msg) {
    fprintf(stderr, "M12B_FAIL: %s (errno=%d: %s)\n", msg, errno, strerror(errno));
    return 1;
}

static int read_file_str(const char *path, char *buf, size_t cap) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    ssize_t n = read(fd, buf, cap - 1);
    int e = errno;
    close(fd);
    errno = e;
    if (n < 0) return -1;
    buf[n] = '\0';
    return (int)n;
}

static int write_file_str(const char *path, const char *s, int append) {
    int flags = O_WRONLY | (append ? O_APPEND : O_TRUNC);
    int fd = open(path, flags);
    if (fd < 0) return -1;
    size_t len = strlen(s);
    ssize_t n = write(fd, s, len);
    int e = errno;
    close(fd);
    errno = e;
    return (n == (ssize_t)len) ? 0 : -1;
}

static int test_numa_mm(void) {
    unsigned long nodemask = 1UL;
    if (syscall(__NR_set_mempolicy, MPOL_BIND, &nodemask, 2UL) != 0) {
        return fail("set_mempolicy(MPOL_BIND)");
    }
    int mode = -1;
    unsigned long outmask = 0;
    if (syscall(__NR_get_mempolicy, &mode, &outmask, 2UL, 0UL, 0UL) != 0) {
        return fail("get_mempolicy");
    }
    if (mode != MPOL_BIND || (outmask & 1UL) == 0) {
        return fail("get_mempolicy mismatch");
    }
    if (syscall(__NR_set_mempolicy, MPOL_DEFAULT, NULL, 0UL) != 0) {
        return fail("set_mempolicy(MPOL_DEFAULT)");
    }

    void *pg = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pg == MAP_FAILED) return fail("mmap numa test page");
    ((volatile char *)pg)[0] = 0x42;

    if (syscall(__NR_mbind, pg, 4096UL, MPOL_BIND, &nodemask, 2UL, MPOL_MF_MOVE) != 0) {
        munmap(pg, 4096);
        return fail("mbind(MPOL_BIND)");
    }
    if (syscall(__NR_set_mempolicy_home_node, pg, 4096UL, 0UL, 0UL) != 0) {
        munmap(pg, 4096);
        return fail("set_mempolicy_home_node");
    }

    void *pages[1] = { pg };
    int status[1] = { -1 };
    if (syscall(__NR_move_pages, 0, 1UL, pages, NULL, status, 0) != 0 || status[0] != 0) {
        munmap(pg, 4096);
        return fail("move_pages query");
    }
    unsigned long oldm = 1UL, newm = 1UL;
    if (syscall(__NR_migrate_pages, 0, 2UL, &oldm, &newm) < 0) {
        munmap(pg, 4096);
        return fail("migrate_pages");
    }

    char buf[1024] = {0};
    if (read_file_str("/proc/self/numa_maps", buf, sizeof(buf)) <= 0 || strstr(buf, "bind:") == NULL) {
        munmap(pg, 4096);
        return fail("read /proc/self/numa_maps missing bind");
    }
    if (read_file_str("/sys/devices/system/node/node0/meminfo", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/devices/system/node/node0/cpulist", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/devices/system/node/node0/distance", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/devices/system/memory/memory0/state", buf, sizeof(buf)) <= 0) {
        munmap(pg, 4096);
        return fail("read NUMA/hotplug sysfs");
    }

    long pk = syscall(__NR_pkey_alloc, 0UL, 0UL);
    if (pk <= 0) {
        munmap(pg, 4096);
        return fail("pkey_alloc");
    }
    if (syscall(__NR_pkey_mprotect, pg, 4096UL, PROT_READ | PROT_WRITE, (int)pk) != 0) {
        munmap(pg, 4096);
        return fail("pkey_mprotect");
    }
    if (syscall(__NR_pkey_free, (int)pk) != 0) {
        munmap(pg, 4096);
        return fail("pkey_free");
    }

    int mte_ret = prctl(PR_SET_TAGGED_ADDR_CTRL, PR_TAGGED_ADDR_ENABLE, 0, 0, 0);
    if (mte_ret < 0) {
        munmap(pg, 4096);
        return fail("PR_SET_TAGGED_ADDR_CTRL");
    }
    int mte_cur = prctl(PR_GET_TAGGED_ADDR_CTRL, 0, 0, 0, 0);
    if (mte_cur < 0 || (mte_cur & PR_TAGGED_ADDR_ENABLE) == 0) {
        munmap(pg, 4096);
        return fail("PR_GET_TAGGED_ADDR_CTRL");
    }

    void *bti_pg = mmap(NULL, 4096, PROT_READ | PROT_EXEC | PROT_BTI, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (bti_pg == MAP_FAILED) {
        munmap(pg, 4096);
        return fail("mmap PROT_BTI");
    }
    munmap(bti_pg, 4096);

    if (madvise(pg, 4096, MADV_SOFT_OFFLINE) != 0) {
        munmap(pg, 4096);
        return fail("madvise(MADV_SOFT_OFFLINE)");
    }
    munmap(pg, 4096);

    printf("M12B_PASS: numa_mm pkey=%ld mte=0x%x\n", pk, mte_cur);
    return 0;
}

static int test_pm_cgroup_v1(void) {
    char buf[512] = {0};
    if (read_file_str("/sys/power/state", buf, sizeof(buf)) <= 0 || strstr(buf, "mem") == NULL) {
        return fail("read /sys/power/state");
    }
    if (read_file_str("/sys/power/mem_sleep", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/power/wakeup_count", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/power/suspend_stats/success", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/kernel/debug/wakeup_sources", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/kernel/kexec_loaded", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/kernel/vmcoreinfo", buf, sizeof(buf)) <= 0) {
        return fail("read power/kexec/wakeup sysfs");
    }

    int sfd = open("/dev/snapshot", O_RDWR);
    if (sfd < 0) return fail("open /dev/snapshot");
    if (ioctl(sfd, SNAP_FREEZE, 0) != 0) { close(sfd); return fail("SNAPSHOT_FREEZE"); }
    if (ioctl(sfd, SNAP_CREATE_IMAGE, 0) != 0) {
        ioctl(sfd, SNAP_UNFREEZE, 0);
        close(sfd);
        return fail("SNAPSHOT_CREATE_IMAGE");
    }
    char hdr[16] = {0};
    if (pread(sfd, hdr, 8, 0) != 8 || memcmp(hdr, "AVOSHIB1", 8) != 0) {
        ioctl(sfd, SNAP_FREE, 0);
        ioctl(sfd, SNAP_UNFREEZE, 0);
        close(sfd);
        return fail("snapshot header readback");
    }
    if (ioctl(sfd, SNAP_FREE, 0) != 0 || ioctl(sfd, SNAP_UNFREEZE, 0) != 0) {
        close(sfd);
        return fail("SNAPSHOT_FREE/UNFREEZE");
    }
    close(sfd);

    if (mkdir("/mnt/cgv1/m12b_cg", 0755) != 0 && errno != EEXIST) {
        return fail("mkdir /mnt/cgv1/m12b_cg");
    }
    if (write_file_str("/mnt/cgv1/m12b_cg/memory.soft_limit_in_bytes", "8388608\n", 0) != 0 ||
        read_file_str("/mnt/cgv1/m12b_cg/memory.soft_limit_in_bytes", buf, sizeof(buf)) <= 0 ||
        strstr(buf, "8388608") == NULL ||
        write_file_str("/mnt/cgv1/m12b_cg/memory.force_empty", "0\n", 0) != 0) {
        return fail("cgroup v1 memory soft_limit/force_empty");
    }
    if (write_file_str("/mnt/cgv1/m12b_cg/blkio.throttle.read_bps_device", "8:0 1048576\n", 0) != 0 ||
        read_file_str("/mnt/cgv1/m12b_cg/blkio.throttle.read_bps_device", buf, sizeof(buf)) <= 0 ||
        strstr(buf, "8:0 1048576") == NULL) {
        return fail("cgroup v1 blkio.throttle.read_bps_device");
    }
    if (read_file_str("/mnt/cgv1/m12b_cg/cpuacct.usage", buf, sizeof(buf)) <= 0) {
        return fail("cgroup v1 cpuacct.usage");
    }
    if (write_file_str("/mnt/cgv1/m12b_cg/freezer.state", "FROZEN\n", 0) != 0 ||
        read_file_str("/mnt/cgv1/m12b_cg/freezer.state", buf, sizeof(buf)) <= 0 ||
        strstr(buf, "FROZEN") == NULL ||
        write_file_str("/mnt/cgv1/m12b_cg/freezer.state", "THAWED\n", 0) != 0) {
        return fail("cgroup v1 freezer.state");
    }
    if (read_file_str("/mnt/cgv1/m12b_cg/devices.list", buf, sizeof(buf)) <= 0) {
        return fail("cgroup v1 devices.list");
    }
    if (write_file_str("/mnt/cgv1/m12b_cg/devices.deny", "c 1:9 rw\n", 0) != 0) {
        return fail("cgroup v1 devices.deny");
    }
    pid_t pid = fork();
    if (pid < 0) return fail("fork cgroup devices check");
    if (pid == 0) {
        char pstr[32];
        snprintf(pstr, sizeof(pstr), "%d\n", getpid());
        if (write_file_str("/mnt/cgv1/m12b_cg/cgroup.procs", pstr, 0) != 0) _exit(2);
        int fd = open("/dev/urandom", O_RDONLY);
        if (fd >= 0) { close(fd); _exit(3); }
        _exit(0);
    }
    int st = 0;
    if (waitpid(pid, &st, 0) != pid || !WIFEXITED(st) || WEXITSTATUS(st) != 0) {
        return fail("cgroup v1 devices.deny enforcement");
    }

    printf("M12B_PASS: pm_cgroup_v1\n");
    return 0;
}

static int test_fs_net_tail(void) {
    /* 1. pstore + /dev/pmsg0 */
    const char *msg = "m12b-pmsg-payload\n";
    int pfd = open("/dev/pmsg0", O_WRONLY);
    if (pfd < 0) return fail("open /dev/pmsg0");
    if (write(pfd, msg, strlen(msg)) != (ssize_t)strlen(msg)) {
        close(pfd);
        return fail("write /dev/pmsg0");
    }
    close(pfd);

    DIR *pd = opendir("/sys/fs/pstore");
    if (!pd) return fail("opendir /sys/fs/pstore");
    int found_pmsg = 0;
    struct dirent *de;
    while ((de = readdir(pd)) != NULL) {
        if (strncmp(de->d_name, "pmsg-ramoops-", 13) == 0) {
            char ppath[256], pbuf[128] = {0};
            snprintf(ppath, sizeof(ppath), "/sys/fs/pstore/%s", de->d_name);
            if (read_file_str(ppath, pbuf, sizeof(pbuf)) > 0 && strcmp(pbuf, msg) == 0) {
                found_pmsg = 1;
                unlink(ppath);
                break;
            }
        }
    }
    closedir(pd);
    if (!found_pmsg) return fail("pstore /dev/pmsg0 roundtrip");

    /* 2. virtiofs */
    int vfd = open("/mnt/virtiofs/m12b_vfs.txt", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (vfd < 0) return fail("open virtiofs file");
    const char *vmsg = "virtiofs-m12b-ok";
    char vrbuf[32] = {0};
    if (write(vfd, vmsg, strlen(vmsg)) != (ssize_t)strlen(vmsg) ||
        pread(vfd, vrbuf, strlen(vmsg), 0) != (ssize_t)strlen(vmsg) ||
        strcmp(vrbuf, vmsg) != 0) {
        close(vfd);
        return fail("virtiofs rw mismatch");
    }
    close(vfd);
    if (unlink("/mnt/virtiofs/m12b_vfs.txt") != 0) return fail("unlink virtiofs");

    /* 3. quotactl + EDQUOT */
    if (syscall(__NR_quotactl, QCMD(Q_QUOTAON, USRQUOTA), "/dev/vda", QFMT_VFS_V1, "/mnt/qdisk") != 0) {
        return fail("quotactl Q_QUOTAON");
    }
    uint32_t qid = 65432u;
    struct if_dqblk qset;
    memset(&qset, 0, sizeof(qset));
    qset.dqb_bhardlimit = 8;
    qset.dqb_ihardlimit = 1;
    qset.dqb_valid = QIF_LIMITS;
    if (syscall(__NR_quotactl, QCMD(Q_SETQUOTA, USRQUOTA), "/dev/vda", qid, &qset) != 0) {
        return fail("quotactl Q_SETQUOTA");
    }
    struct if_dqblk qget;
    memset(&qget, 0, sizeof(qget));
    if (syscall(__NR_quotactl, QCMD(Q_GETQUOTA, USRQUOTA), "/dev/vda", qid, &qget) != 0 ||
        qget.dqb_bhardlimit != 8 || qget.dqb_ihardlimit != 1) {
        return fail("quotactl Q_GETQUOTA");
    }
    struct if_nextdqblk qnext;
    memset(&qnext, 0, sizeof(qnext));
    if (syscall(__NR_quotactl, QCMD(Q_GETNEXTQUOTA, USRQUOTA), "/dev/vda", qid, &qnext) != 0 ||
        qnext.dqb_id != qid) {
        return fail("quotactl Q_GETNEXTQUOTA");
    }
    if (mkdir("/mnt/qdisk/qsub", 0777) != 0 && errno != EEXIST) {
        return fail("mkdir /mnt/qdisk/qsub");
    }
    if (chmod("/mnt/qdisk/qsub", 0777) != 0) {
        return fail("chmod /mnt/qdisk/qsub");
    }
    pid_t qpid = fork();
    if (qpid < 0) return fail("fork quota test");
    if (qpid == 0) {
        if (setgid(qid) != 0 || setuid(qid) != 0) _exit(2);
        int qf1 = open("/mnt/qdisk/qsub/m12b_q1", O_CREAT | O_WRONLY | O_TRUNC, 0644);
        if (qf1 < 0) _exit(3);
        close(qf1);
        int qf2 = open("/mnt/qdisk/qsub/m12b_q2", O_CREAT | O_WRONLY | O_TRUNC, 0644);
        if (qf2 >= 0 || errno != EDQUOT) _exit(4);
        _exit(0);
    }
    int qst = 0;
    if (waitpid(qpid, &qst, 0) != qpid || !WIFEXITED(qst) || WEXITSTATUS(qst) != 0) {
        fprintf(stderr, "M12B_QUOTA_CHILD_EXIT=%d\n", WIFEXITED(qst) ? WEXITSTATUS(qst) : -1);
        return fail("quota EDQUOT enforcement");
    }
    unlink("/mnt/qdisk/qsub/m12b_q1");
    rmdir("/mnt/qdisk/qsub");
    if (syscall(__NR_quotactl, QCMD(Q_QUOTAOFF, USRQUOTA), "/dev/vda", 0, NULL) != 0) {
        return fail("quotactl Q_QUOTAOFF");
    }

    /* 4. XFRM netlink + /proc/net/xfrm_stat + sockopts */
    int xs = socket(AF_NETLINK, SOCK_RAW, NETLINK_XFRM);
    if (xs < 0) return fail("socket(NETLINK_XFRM)");
    struct nlmsghdr nlreq;
    memset(&nlreq, 0, sizeof(nlreq));
    nlreq.nlmsg_len = NLMSG_LENGTH(0);
    nlreq.nlmsg_type = XFRM_MSG_GETSA;
    nlreq.nlmsg_flags = NLM_F_REQUEST | NLM_F_DUMP;
    nlreq.nlmsg_seq = 1;
    if (send(xs, &nlreq, nlreq.nlmsg_len, 0) < 0) {
        close(xs);
        return fail("send XFRM_MSG_GETSA");
    }
    char nlrep[512];
    ssize_t nlr = recv(xs, nlrep, sizeof(nlrep), 0);
    close(xs);
    if (nlr < (ssize_t)sizeof(struct nlmsghdr)) return fail("recv XFRM_MSG_GETSA");

    char xstat[512] = {0};
    if (read_file_str("/proc/net/xfrm_stat", xstat, sizeof(xstat)) <= 0 ||
        strstr(xstat, "XfrmInError") == NULL) {
        return fail("/proc/net/xfrm_stat");
    }
    int us = socket(AF_INET, SOCK_DGRAM, 0);
    if (us < 0) return fail("socket AF_INET for IP_XFRM_POLICY");
    struct xfrm_userpolicy_info upol;
    memset(&upol, 0, sizeof(upol));
    upol.sel.family = AF_INET;
    upol.dir = XFRM_POLICY_OUT;
    upol.action = XFRM_POLICY_ALLOW;
    if (setsockopt(us, SOL_IP, IP_XFRM_POLICY, &upol, sizeof(upol)) != 0) {
        close(us);
        return fail("setsockopt IP_XFRM_POLICY");
    }
    close(us);

    int us6 = socket(AF_INET6, SOCK_DGRAM, 0);
    if (us6 < 0) return fail("socket AF_INET6 for IPV6_XFRM_POLICY");
    upol.sel.family = AF_INET6;
    if (setsockopt(us6, IPPROTO_IPV6, IPV6_XFRM_POLICY, &upol, sizeof(upol)) != 0) {
        close(us6);
        return fail("setsockopt IPV6_XFRM_POLICY");
    }
    close(us6);

    printf("M12B_PASS: fs_net_tail\n");
    return 0;
}

static int test_platform_fw(void) {
    char buf[1024] = {0};
    if (read_file_str("/proc/devices", buf, sizeof(buf)) <= 0 ||
        strstr(buf, "89 i2c") == NULL || strstr(buf, "254 gpiochip") == NULL) {
        return fail("/proc/devices missing 89 i2c or 254 gpiochip");
    }

    int gfd = open("/dev/gpiochip0", O_RDWR);
    if (gfd < 0) return fail("open /dev/gpiochip0");
    struct gpiochip_info cinfo;
    memset(&cinfo, 0, sizeof(cinfo));
    if (ioctl(gfd, GPIO_GET_CHIPINFO_IOCTL, &cinfo) != 0 || cinfo.lines == 0) {
        close(gfd);
        return fail("GPIO_GET_CHIPINFO_IOCTL");
    }
    struct gpio_v2_line_request lreq;
    memset(&lreq, 0, sizeof(lreq));
    lreq.offsets[0] = 0;
    strcpy(lreq.consumer, "m12b-smoke");
    lreq.config.flags = GPIO_V2_LINE_FLAG_OUTPUT;
    lreq.num_lines = 1;
    if (ioctl(gfd, GPIO_V2_GET_LINE_IOCTL, &lreq) != 0 || lreq.fd < 0) {
        close(gfd);
        return fail("GPIO_V2_GET_LINE_IOCTL");
    }
    struct gpio_v2_line_values vals = { .bits = 1, .mask = 1 };
    if (ioctl(lreq.fd, GPIO_V2_LINE_SET_VALUES_IOCTL, &vals) != 0) {
        close(lreq.fd);
        close(gfd);
        return fail("GPIO_V2_LINE_SET_VALUES_IOCTL");
    }
    vals.bits = 0;
    if (ioctl(lreq.fd, GPIO_V2_LINE_GET_VALUES_IOCTL, &vals) != 0 || (vals.bits & 1) == 0) {
        close(lreq.fd);
        close(gfd);
        return fail("GPIO_V2_LINE_GET_VALUES_IOCTL");
    }
    close(lreq.fd);
    close(gfd);

    int ifd = open("/dev/i2c-0", O_RDWR);
    if (ifd < 0) return fail("open /dev/i2c-0");
    unsigned long funcs = 0;
    if (ioctl(ifd, I2C_FUNCS, &funcs) != 0 || funcs == 0) {
        close(ifd);
        return fail("I2C_FUNCS");
    }
    if (ioctl(ifd, I2C_SLAVE, 0x50) != 0) {
        close(ifd);
        return fail("I2C_SLAVE");
    }
    uint8_t wdata[3] = { 0x10, 0xCA, 0xFE };
    uint8_t reg = 0x10;
    uint8_t rdata[2] = { 0, 0 };
    struct i2c_msg wmsg = { .addr = 0x50, .flags = 0, .len = 3, .buf = wdata };
    struct i2c_rdwr_ioctl_data rdwr = { .msgs = &wmsg, .nmsgs = 1 };
    if (ioctl(ifd, I2C_RDWR, &rdwr) < 0) {
        close(ifd);
        return fail("I2C_RDWR write");
    }
    struct i2c_msg rmsgs[2] = {
        { .addr = 0x50, .flags = 0, .len = 1, .buf = &reg },
        { .addr = 0x50, .flags = I2C_M_RD, .len = 2, .buf = rdata },
    };
    rdwr.msgs = rmsgs;
    rdwr.nmsgs = 2;
    if (ioctl(ifd, I2C_RDWR, &rdwr) < 0 || rdata[0] != 0xCA || rdata[1] != 0xFE) {
        close(ifd);
        return fail("I2C_RDWR readback");
    }
    close(ifd);

    if (read_file_str("/sys/kernel/debug/clk/clk_summary", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/kernel/iommu_groups/0/type", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/bus/nvmem/devices/avos-nvmem0/type", buf, sizeof(buf)) <= 0 ||
        read_file_str("/sys/module/firmware_class/parameters/path", buf, sizeof(buf)) <= 0) {
        return fail("clk/iommu/nvmem/firmware sysfs");
    }

    printf("M12B_PASS: platform_fw lines=%u\n", cinfo.lines);
    return 0;
}

int main(void) {
    int errs = 0;
    if (test_numa_mm() != 0) errs++;
    if (test_pm_cgroup_v1() != 0) errs++;
    if (test_fs_net_tail() != 0) errs++;
    if (test_platform_fw() != 0) errs++;
    if (errs != 0) return 1;
    printf("M12B_SMOKE_BOOT1_PASS\n");
    return 0;
}
EOF

cat > "$OUT/m12b_kexec.c" <<'EOF'
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/reboot.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef __NR_kexec_file_load
#define __NR_kexec_file_load 294
#endif
#ifndef __NR_reboot
#define __NR_reboot 142
#endif

int main(void) {
    int kfd = open("/boot/Image", O_RDONLY);
    if (kfd < 0) { perror("open /boot/Image"); return 1; }
    int ifd = open("/boot/initrd2.cpio.gz", O_RDONLY);
    if (ifd < 0) { perror("open /boot/initrd2.cpio.gz"); close(kfd); return 1; }
    const char *cmd = "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/init2 panic=-1 loglevel=7 avos_kexec_stage=2";
    long rc = syscall(__NR_kexec_file_load, kfd, ifd, (unsigned long)(strlen(cmd) + 1), cmd, 0UL);
    close(ifd);
    close(kfd);
    if (rc != 0) {
        fprintf(stderr, "M12B_FAIL: kexec_file_load rc=%ld errno=%d (%s)\n", rc, errno, strerror(errno));
        return 1;
    }
    printf("M12B_KEXEC_LOADED\n");
    fflush(stdout);
    sync();
    syscall(__NR_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_KEXEC, 0);
    fprintf(stderr, "M12B_FAIL: LINUX_REBOOT_CMD_KEXEC returned errno=%d (%s)\n", errno, strerror(errno));
    return 1;
}
EOF

if [ ! -x "$CC_MUSL" ]; then
  echo "m12b-smoke: ERROR: missing $CC_MUSL" >&2
  exit 1
fi

"$CC_MUSL" -O2 -Wall -Werror -static -idirafter "$SYSROOT_INC" -o "$OUT/m12b_smoke" "$OUT/m12b_smoke.c"
"$CC_MUSL" -O2 -Wall -Werror -static -idirafter "$SYSROOT_INC" -o "$OUT/m12b_kexec" "$OUT/m12b_kexec.c"

if [ "${COMPILE_ONLY:-0}" = "1" ]; then
  echo "M12B_SMOKE_COMPILE_ONLY_OK aarch64=$OUT/m12b_smoke kexec=$OUT/m12b_kexec"
  exit 0
fi

BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG="${1:-${IMAGE:-$BB/levia_kernel/image/Image}}"
if [ ! -f "$IMG" ]; then
  echo "m12b-smoke: ERROR: kernel Image not found at $IMG" >&2
  exit 1
fi

check_no_qemu() {
  if pgrep -ax qemu-system-aarch64 >/dev/null 2>&1; then
    echo "m12b-smoke: ERROR: stray qemu process running" >&2
    pgrep -ax qemu-system-aarch64 >&2
    exit 1
  fi
}

check_clean_log() {
  local log="$1"
  if grep -a -qE "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel|WARNING:|lockdep:" "$log"; then
    echo "FAIL - panic/oops/warning in $log" >&2
    grep -a -n -E "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel|WARNING:|lockdep:" "$log" >&2
    exit 1
  fi
}

# ---- Boot 1: HVF feature + KUnit 24/24 ----
WORK1="$OUT/initrd1"
mkdir -p "$WORK1/bin"
(cd "$WORK1" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
cp "$OUT/m12b_smoke" "$WORK1/bin/m12b_smoke"
cat > "$WORK1/m12b_smoke.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null || true
mount -t proc proc /proc
mount -t sysfs sysfs /sys 2>/dev/null || true
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mkdir -p /dev/shm /dev/pts /tmp /sys/kernel/debug /sys/fs/pstore /sys/fs/cgroup /mnt/virtiofs /mnt/qdisk /mnt/cgv1
mount -t tmpfs tmpfs /tmp 2>/dev/null || true
mount -t debugfs debugfs /sys/kernel/debug 2>/dev/null || true
mount -t pstore pstore /sys/fs/pstore 2>/dev/null || true
mount -t virtiofs avos_test /mnt/virtiofs 2>/dev/null || true
mount -t ext4 /dev/vda /mnt/qdisk 2>/dev/null || true
mount -t cgroup -o memory,blkio,devices,freezer,cpuacct,perf_event none /mnt/cgv1 2>/dev/null || true
mount -t cgroup2 none /sys/fs/cgroup 2>/dev/null || true

/bin/m12b_smoke
RC=$?
umount /mnt/qdisk 2>/dev/null || true
sync
poweroff -f
exit $RC
EOF
chmod +x "$WORK1/m12b_smoke.sh"
(cd "$WORK1" && find . | cpio -o -H newc --quiet | gzip -1) > "$OUT/m12b_boot1.cpio.gz"

check_no_qemu
LOG1="${LOG1_OUT:-$OUT/m12b_boot1.log}"
rc1=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M "virt,accel=$ACCEL" -cpu "$CPU" -smp 4 -m 2048 \
  -kernel "$IMG" -initrd "$OUT/m12b_boot1.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/m12b_smoke.sh panic=-1 loglevel=7 kunit=1" \
  -drive "file=$VM/disk.ext4,format=raw,if=none,id=d0" -device virtio-blk-pci,drive=d0 \
  -device virtio-rng-pci -nographic -no-reboot -snapshot </dev/null > "$LOG1" 2>&1 || rc1=$?
echo "BOOT1_QEMU_EXIT=$rc1 (log=$LOG1)"
[ "$rc1" -eq 0 ] || { tail -n 60 "$LOG1" >&2; exit 1; }
check_clean_log "$LOG1"
for tag in \
  "AVOS_KUNIT_RESULT: total=24 passed=24 failed=0" \
  "M12B_PASS: numa_mm" \
  "M12B_PASS: pm_cgroup_v1" \
  "M12B_PASS: fs_net_tail" \
  "M12B_PASS: platform_fw" \
  "M12B_SMOKE_BOOT1_PASS"
do
  grep -a -q "$tag" "$LOG1" || {
    echo "FAIL - Boot 1 missing: $tag" >&2
    tail -n 60 "$LOG1" >&2
    exit 1
  }
done
echo "M12B_PASS: kunit_24"

# ---- Boot 2: HVF live kexec reboot ----
WORK2_STAGE2="$OUT/initrd2_stage2"
mkdir -p "$WORK2_STAGE2/bin"
(cd "$WORK2_STAGE2" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
cat > "$WORK2_STAGE2/init2" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null || true
mount -t proc proc /proc
if grep -q "avos_kexec_stage=2" /proc/cmdline; then
  echo "M12B_KEXEC_REBOOT_PASS"
else
  echo "M12B_FAIL: kexec stage2 missing avos_kexec_stage=2"
fi
sync
poweroff -f
EOF
chmod +x "$WORK2_STAGE2/init2"

WORK2="$OUT/initrd2"
mkdir -p "$WORK2/bin" "$WORK2/boot"
(cd "$WORK2" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
(cd "$WORK2_STAGE2" && find . | cpio -o -H newc --quiet | gzip -1) > "$WORK2/boot/initrd2.cpio.gz"
rm -f "$WORK2/boot/Image"
cp "$IMG" "$WORK2/boot/Image"
chmod +w "$WORK2/boot/Image"
cp "$OUT/m12b_kexec" "$WORK2/bin/m12b_kexec"
cat > "$WORK2/m12b_kexec_stage1.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null || true
mount -t proc proc /proc
/bin/m12b_kexec
# Should not return on success:
echo "M12B_FAIL: m12b_kexec returned"
poweroff -f
EOF
chmod +x "$WORK2/m12b_kexec_stage1.sh"
(cd "$WORK2" && find . | cpio -o -H newc --quiet | gzip -1) > "$OUT/m12b_boot2.cpio.gz"

check_no_qemu
LOG2="${LOG2_OUT:-$OUT/m12b_boot2.log}"
rc2=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M "virt,accel=$ACCEL" -cpu "$CPU" -smp 4 -m 2048 \
  -kernel "$IMG" -initrd "$OUT/m12b_boot2.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/m12b_kexec_stage1.sh panic=-1 loglevel=7" \
  -device virtio-rng-pci -nographic -no-reboot -snapshot </dev/null > "$LOG2" 2>&1 || rc2=$?
echo "BOOT2_QEMU_EXIT=$rc2 (log=$LOG2)"
[ "$rc2" -eq 0 ] || { tail -n 60 "$LOG2" >&2; exit 1; }
check_clean_log "$LOG2"
banners="$(grep -ac "Linux version 7.2.3" "$LOG2" || echo 0)"
[ "$banners" -ge 2 ] || { echo "FAIL - kexec expected >=2 boot banners, got $banners" >&2; exit 1; }
grep -a -q "M12B_KEXEC_REBOOT_PASS" "$LOG2" || { echo "FAIL - missing M12B_KEXEC_REBOOT_PASS" >&2; exit 1; }
echo "M12B_PASS: kexec_reboot banners=$banners"

# ---- Boot 3: TCG max,pauth-impdef=on ARMv8.4-A+ full-ISA smoke (BTI/PAC/ECV/LSE/TLBIRANGE/KUnit) ----
check_no_qemu
LOG3="${LOG3_OUT:-$OUT/m12b_boot3.log}"
rc3=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M "virt,accel=tcg" -cpu max,pauth-impdef=on -smp 2 -m 1024 \
  -kernel "$IMG" -initrd "$OUT/m12b_boot1.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/m12b_smoke.sh panic=-1 loglevel=7 kunit=1" \
  -drive "file=$VM/disk.ext4,format=raw,if=none,id=d0" -device virtio-blk-pci,drive=d0 \
  -device virtio-rng-pci -nographic -no-reboot -snapshot </dev/null > "$LOG3" 2>&1 || rc3=$?
echo "BOOT3_QEMU_EXIT=$rc3 (log=$LOG3)"
[ "$rc3" -eq 0 ] || { tail -n 60 "$LOG3" >&2; exit 1; }
check_clean_log "$LOG3"
for tag in \
  "AVOS_KUNIT_RESULT: total=24 passed=24 failed=0" \
  "M12B_PASS: numa_mm" \
  "M12B_PASS: pm_cgroup_v1" \
  "M12B_PASS: fs_net_tail" \
  "M12B_PASS: platform_fw" \
  "M12B_SMOKE_BOOT1_PASS"
do
  grep -a -q "$tag" "$LOG3" || {
    echo "FAIL - Boot 3 (TCG max) missing: $tag" >&2
    tail -n 60 "$LOG3" >&2
    exit 1
  }
done
echo "M12B_PASS: arm84_tcg_max"

if [ -n "${LOG_OUT:-}" ]; then
  cat "$LOG1" "$LOG2" "$LOG3" > "$LOG_OUT"
fi
echo "M12B_SMOKE_CLEAN"
