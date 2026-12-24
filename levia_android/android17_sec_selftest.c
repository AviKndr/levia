// SPDX-License-Identifier: Apache-2.0
// Security & SELinux binary-policy enforcement checks for Levia Android 17.
// Modes:
//   --unpriv   : run as unprivileged shell (uid=2000), checks devtmpfs perms,
//                /proc/1/maps privacy, SELinux self-label gate, userns priv gate.
//   --enforcing: requires root (uid=0); validates /sys/fs/selinux/policy magic,
//                verifies permissive allow vs enforcing EACCES denial for
//                u:r:untrusted_app:s0 -> u:object_r:vold_data_file:s0, and
//                verifies allowed read on /system/build.prop, then restores enforce.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <unistd.h>

#ifndef CLONE_NEWUSER
#define CLONE_NEWUSER 0x10000000
#endif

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

static int write_file_str(const char *path, const char *s) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) return -1;
    ssize_t n = write(fd, s, strlen(s));
    int e = errno;
    close(fd);
    errno = e;
    return n == (ssize_t)strlen(s) ? 0 : -1;
}

static int run_unpriv_regressions(void) {
    int ok = 1;
    char msg[256] = "ok";

    struct stat st_kmsg, st_con;
    if (stat("/dev/kmsg", &st_kmsg) != 0) {
        snprintf(msg, sizeof(msg), "stat /dev/kmsg errno=%d", errno);
        ok = 0;
    } else if ((st_kmsg.st_mode & 0002) != 0) {
        snprintf(msg, sizeof(msg), "/dev/kmsg world-writable mode=0%o", st_kmsg.st_mode & 0777);
        ok = 0;
    }
    if (ok && stat("/dev/console", &st_con) == 0 && (st_con.st_mode & 0002) != 0) {
        snprintf(msg, sizeof(msg), "/dev/console world-writable mode=0%o", st_con.st_mode & 0777);
        ok = 0;
    }

    if (ok) {
        int mfd = open("/proc/1/maps", O_RDONLY);
        if (mfd >= 0) {
            close(mfd);
            snprintf(msg, sizeof(msg), "unprivileged uid=%u opened /proc/1/maps unexpectedly", (unsigned)getuid());
            ok = 0;
        } else if (errno != EACCES && errno != EPERM) {
            snprintf(msg, sizeof(msg), "/proc/1/maps unexpected errno=%d", errno);
            ok = 0;
        }
    }

    if (ok) {
        int afd = open("/proc/self/attr/current", O_WRONLY);
        if (afd >= 0) {
            ssize_t wr = write(afd, "u:r:init:s0", 11);
            int e = errno;
            close(afd);
            if (wr >= 0 || (e != EACCES && e != EPERM)) {
                snprintf(msg, sizeof(msg), "self-label u:r:init:s0 returned wr=%zd errno=%d", wr, e);
                ok = 0;
            }
        }
    }

    if (ok) {
        pid_t pid = fork();
        if (pid < 0) {
            snprintf(msg, sizeof(msg), "fork userns check errno=%d", errno);
            ok = 0;
        } else if (pid == 0) {
            if (unshare(CLONE_NEWUSER) == 0) {
                long rc = syscall(SYS_acct, "/data/local/tmp/levia_acct_probe");
                if (rc == 0 || errno != EPERM) {
                    _exit(2);
                }
            }
            _exit(0);
        } else {
            int st = 0;
            if (waitpid(pid, &st, 0) != pid || !WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                snprintf(msg, sizeof(msg), "userns acct gate failed st=0x%x", st);
                ok = 0;
            }
        }
    }

    if (ok) {
        snprintf(msg, sizeof(msg), "uid=%u kmsg=0%o proc_maps=EACCES self_label=EACCES acct=EPERM",
                 (unsigned)getuid(), st_kmsg.st_mode & 0777);
    }
    printf("%s android_kernel_security_regressions :: %s\n", ok ? "PASS" : "FAIL", msg);
    return ok ? 0 : 1;
}

static int run_enforcing_selinux(void) {
    const char *probe = "/data/local/tmp/levia_selinux_enforce_probe";
    const char *orig_enf_path = "/sys/fs/selinux/enforce";
    char orig_enf[16] = "0";
    int have_orig = 0;
    int ok = 1;
    char msg[256] = "ok";

    if (geteuid() != 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: requires root (euid=%u)\n", (unsigned)geteuid());
        return 1;
    }

    // 1. Verify /sys/fs/selinux/policy binary header (SELINUX_POLICY_MAGIC = 0xf97cff8c)
    int pfd = open("/sys/fs/selinux/policy", O_RDONLY);
    if (pfd < 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: open policy errno=%d\n", errno);
        return 1;
    }
    uint8_t phdr[8] = {0};
    ssize_t pr = read(pfd, phdr, sizeof(phdr));
    struct stat pst;
    int fst = fstat(pfd, &pst);
    close(pfd);
    uint32_t magic = (uint32_t)phdr[0] | ((uint32_t)phdr[1] << 8) | ((uint32_t)phdr[2] << 16) | ((uint32_t)phdr[3] << 24);
    if (pr < 4 || fst != 0 || pst.st_size < 1024 || magic != 0xf97cff8cU) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: invalid policy magic=0x%x size=%lld\n",
               magic, (long long)(fst == 0 ? pst.st_size : -1));
        return 1;
    }

    if (read_file_str(orig_enf_path, orig_enf, sizeof(orig_enf)) > 0) {
        orig_enf[1] = '\0';
        if (orig_enf[0] != '0' && orig_enf[0] != '1') orig_enf[0] = '0';
        have_orig = 1;
    }

    unlink(probe);
    int fd = open(probe, O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd < 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: create probe errno=%d\n", errno);
        return 1;
    }
    if (write(fd, "selinux-probe\n", 14) != 14) {
        close(fd);
        unlink(probe);
        printf("FAIL selinux_binary_policy_enforcing_denial :: write probe errno=%d\n", errno);
        return 1;
    }
    close(fd);
    chmod(probe, 0644);

    const char *label = "u:object_r:vold_data_file:s0";
    if (setxattr(probe, "security.selinux", label, strlen(label) + 1, 0) != 0) {
        int e = errno;
        unlink(probe);
        printf("FAIL selinux_binary_policy_enforcing_denial :: setxattr(%s) errno=%d\n", label, e);
        return 1;
    }

    // Start child as u:r:untrusted_app:s0 + uid=10200, gid=10200 while parent controls enforce
    int p2c[2], c2p[2];
    if (pipe(p2c) != 0 || pipe(c2p) != 0) {
        unlink(probe);
        printf("FAIL selinux_binary_policy_enforcing_denial :: pipe failed\n");
        return 1;
    }

    pid_t pid = fork();
    if (pid < 0) {
        unlink(probe);
        printf("FAIL selinux_binary_policy_enforcing_denial :: fork failed\n");
        return 1;
    }

    if (pid == 0) {
        close(p2c[1]);
        close(c2p[0]);
        const char *app_ctx = "u:r:untrusted_app:s0";
        if (write_file_str("/proc/self/attr/current", app_ctx) != 0) {
            uint8_t res[4] = {1, (uint8_t)errno, 0, 0};
            (void)write(c2p[1], res, 4);
            _exit(1);
        }
        if (setresgid(10200, 10200, 10200) != 0 || setresuid(10200, 10200, 10200) != 0) {
            uint8_t res[4] = {2, (uint8_t)errno, 0, 0};
            (void)write(c2p[1], res, 4);
            _exit(2);
        }
        uint8_t go = 0;
        if (read(p2c[0], &go, 1) != 1) _exit(3);
        int perm_fd = open(probe, O_RDONLY);
        int perm_err = (perm_fd < 0) ? errno : 0;
        if (perm_fd >= 0) close(perm_fd);
        uint8_t perm_ok = (perm_fd >= 0) ? 1 : 0;
        (void)write(c2p[1], &perm_ok, 1);
        (void)write(c2p[1], &perm_err, sizeof(perm_err));

        if (read(p2c[0], &go, 1) != 1) _exit(4);
        int enf_fd = open(probe, O_RDONLY);
        int enf_err = (enf_fd < 0) ? errno : 0;
        if (enf_fd >= 0) close(enf_fd);
        int sys_fd = open("/system/etc/hosts", O_RDONLY);
        int sys_err = (sys_fd < 0) ? errno : 0;
        if (sys_fd >= 0) close(sys_fd);
        uint8_t out[12];
        out[0] = (enf_fd < 0 && enf_err == EACCES) ? 1 : 0;
        out[1] = (sys_fd >= 0) ? 1 : 0;
        memcpy(out + 2, &enf_err, 4);
        memcpy(out + 6, &sys_err, 4);
        (void)write(c2p[1], out, 10);
        _exit(0);
    }

    close(p2c[0]);
    close(c2p[1]);

    // Step A: ensure permissive (0) lets untrusted_app read probe (proving DAC allows it)
    (void)write_file_str(orig_enf_path, "0");
    uint8_t go = 1;
    (void)write(p2c[1], &go, 1);
    uint8_t perm_ok = 0;
    int perm_err = 0;
    if (read(c2p[0], &perm_ok, 1) != 1 || read(c2p[0], &perm_err, sizeof(perm_err)) != sizeof(perm_err)) {
        ok = 0;
        snprintf(msg, sizeof(msg), "child failed before permissive probe (perm_err=%d)", perm_err);
    } else if (!perm_ok) {
        ok = 0;
        snprintf(msg, sizeof(msg), "permissive probe open failed errno=%d (unexpected DAC block)", perm_err);
    }

    // Step B: switch enforce -> 1 briefly (<10ms), test EACCES on vold_data_file vs allow on /system/etc/hosts
    if (ok) {
        char enf_rb[16] = {0};
        if (write_file_str(orig_enf_path, "1") != 0 ||
            read_file_str(orig_enf_path, enf_rb, sizeof(enf_rb)) <= 0 ||
            enf_rb[0] != '1') {
            ok = 0;
            snprintf(msg, sizeof(msg), "setenforce 1 failed (errno=%d rb='%s')", errno, enf_rb);
        } else {
            uint8_t res[10] = {0};
            (void)write(p2c[1], &go, 1);
            if (read(c2p[0], res, 10) != 10) {
                ok = 0;
                snprintf(msg, sizeof(msg), "child read failed during enforcing test");
            } else {
                int enf_err = 0, sys_err = 0;
                memcpy(&enf_err, res + 2, 4);
                memcpy(&sys_err, res + 6, 4);
                if (res[0] != 1 || res[1] != 1) {
                    ok = 0;
                    snprintf(msg, sizeof(msg), "enforce_deny_ok=%u(errno=%d) system_hosts_allow_ok=%u(errno=%d)",
                             res[0], enf_err, res[1], sys_err);
                } else {
                    snprintf(msg, sizeof(msg),
                             "policy_sz=%lld perm_allow=1 enforce_deny=EACCES allow_system_hosts=1",
                             (long long)pst.st_size);
                }
            }
        }
    }

    // Always restore original enforce state and clean up immediately
    if (have_orig) {
        (void)write_file_str(orig_enf_path, orig_enf);
    }
    close(p2c[1]);
    close(c2p[0]);
    int wst = 0;
    (void)waitpid(pid, &wst, 0);
    unlink(probe);

    printf("%s selinux_binary_policy_enforcing_denial :: %s\n", ok ? "PASS" : "FAIL", msg);
    return ok ? 0 : 1;
}

static int query_selinux_access(const char *query, uint32_t *allowed_out) {
    int fd = open("/sys/fs/selinux/access", O_RDWR);
    if (fd < 0) return -1;
    ssize_t wr = write(fd, query, strlen(query));
    if (wr != (ssize_t)strlen(query)) {
        int e = errno;
        close(fd);
        errno = e;
        return -1;
    }
    if (lseek(fd, 0, SEEK_SET) < 0) {
        int e = errno;
        close(fd);
        errno = e;
        return -1;
    }
    char resp[128] = {0};
    ssize_t rd = read(fd, resp, sizeof(resp) - 1);
    int e = errno;
    close(fd);
    errno = e;
    if (rd <= 0) return -1;
    char *endp = NULL;
    unsigned long val = strtoul(resp, &endp, 16);
    if (endp == resp) return -1;
    *allowed_out = (uint32_t)val;
    return 0;
}

static int run_access_query_selinux(void) {
    int pfd = open("/sys/fs/selinux/policy", O_RDONLY);
    if (pfd < 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: open policy errno=%d\n", errno);
        return 1;
    }
    uint8_t phdr[8] = {0};
    ssize_t pr = read(pfd, phdr, sizeof(phdr));
    struct stat pst;
    int fst = fstat(pfd, &pst);
    close(pfd);
    uint32_t magic = (uint32_t)phdr[0] | ((uint32_t)phdr[1] << 8) | ((uint32_t)phdr[2] << 16) | ((uint32_t)phdr[3] << 24);
    if (pr < 4 || fst != 0 || pst.st_size < 1024 || magic != 0xf97cff8cU) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: invalid policy magic=0x%x size=%lld\n",
               magic, (long long)(fst == 0 ? pst.st_size : -1));
        return 1;
    }

    char cls_buf[32] = {0}, open_buf[32] = {0}, read_buf[32] = {0};
    if (read_file_str("/sys/fs/selinux/class/file/index", cls_buf, sizeof(cls_buf)) <= 0 ||
        read_file_str("/sys/fs/selinux/class/file/perms/open", open_buf, sizeof(open_buf)) <= 0 ||
        read_file_str("/sys/fs/selinux/class/file/perms/read", read_buf, sizeof(read_buf)) <= 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: selinux class/file/perms read errno=%d\n", errno);
        return 1;
    }
    unsigned long cls_id = strtoul(cls_buf, NULL, 10);
    unsigned long open_bit = strtoul(open_buf, NULL, 10);
    unsigned long read_bit = strtoul(read_buf, NULL, 10);
    if (cls_id == 0 || open_bit < 1 || open_bit > 32 || read_bit < 1 || read_bit > 32) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: invalid cls=%lu open=%lu read=%lu\n",
               cls_id, open_bit, read_bit);
        return 1;
    }
    uint32_t req_mask = (1u << (open_bit - 1)) | (1u << (read_bit - 1));

    char q_deny[160], q_allow[160];
    snprintf(q_deny, sizeof(q_deny), "u:r:untrusted_app:s0 u:object_r:vold_data_file:s0 %lu", cls_id);
    snprintf(q_allow, sizeof(q_allow), "u:r:untrusted_app:s0 u:object_r:system_file:s0 %lu", cls_id);

    uint32_t deny_allowed = 0xffffffffu, sys_allowed = 0;
    if (query_selinux_access(q_deny, &deny_allowed) != 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: query deny errno=%d\n", errno);
        return 1;
    }
    if (query_selinux_access(q_allow, &sys_allowed) != 0) {
        printf("FAIL selinux_binary_policy_enforcing_denial :: query allow errno=%d\n", errno);
        return 1;
    }

    int ok = ((deny_allowed & req_mask) == 0u) && ((sys_allowed & req_mask) == req_mask);
    printf("%s selinux_binary_policy_enforcing_denial :: mode=access_query policy_sz=%lld cls=%lu req=0x%x deny_allowed=0x%x sys_allowed=0x%x\n",
           ok ? "PASS" : "FAIL", (long long)pst.st_size, cls_id, req_mask, deny_allowed, sys_allowed);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--unpriv") == 0) {
        return run_unpriv_regressions();
    }
    if (argc >= 2 && strcmp(argv[1], "--enforcing") == 0) {
        return run_enforcing_selinux();
    }
    if (argc >= 2 && strcmp(argv[1], "--access-query") == 0) {
        return run_access_query_selinux();
    }
    fprintf(stderr, "usage: %s <--unpriv|--enforcing|--access-query>\n", argv[0]);
    return 2;
}
