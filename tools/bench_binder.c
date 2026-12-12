// SPDX-License-Identifier: Apache-2.0
// Clean 3-kernel (Levia / Stock Linux 6.18 / Android GKI) Binder sync RTT benchmark.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define BINDER_CTL_ADD          0xc1086201UL
#define BINDER_WRITE_READ       0xc0306201UL
#define BINDER_SET_CONTEXT_MGR  0x40046207UL

#define BC_TRANSACTION          0x40406300U
#define BC_REPLY                0x40406301U
#define BC_FREE_BUFFER          0x40086303U
#define BC_INCREFS              0x40046304U
#define BC_ACQUIRE              0x40046305U
#define BC_INCREFS_DONE         0x40106308U  /* _IOW('c', 8, struct binder_ptr_cookie) */
#define BC_ACQUIRE_DONE         0x40106309U  /* _IOW('c', 9, struct binder_ptr_cookie) */
#define BC_ENTER_LOOPER         0x0000630cU

#define BR_ERROR                0x80047200U
#define BR_OK                   0x00007201U
#define BR_TRANSACTION          0x80407202U
#define BR_REPLY                0x80407203U
#define BR_DEAD_REPLY           0x00007205U
#define BR_TRANSACTION_COMPLETE 0x00007206U
#define BR_INCREFS              0x80107207U
#define BR_ACQUIRE              0x80107208U
#define BR_RELEASE              0x80107209U
#define BR_DECREFS              0x8010720aU
#define BR_NOOP                 0x0000720cU
#define BR_SPAWN_LOOPER         0x0000720dU
#define BR_FINISHED             0x0000720eU
#define BR_FAILED_REPLY         0x00007211U
#define BR_FROZEN_REPLY         0x00007212U

#define BINDER_TYPE_BINDER      0x73622a85U
#define BINDER_TYPE_HANDLE      0x73682a85U

struct k_binder_wr {
    int64_t write_size;
    int64_t write_consumed;
    uint64_t write_buffer;
    int64_t read_size;
    int64_t read_consumed;
    uint64_t read_buffer;
};

struct k_ptr_cookie {
    uint64_t ptr;
    uint64_t cookie;
};

struct k_flat_obj {
    uint32_t type;
    uint32_t flags;
    uint64_t ptr;
    uint64_t cookie;
};

struct k_binder_txn {
    uint64_t target;
    uint64_t cookie;
    uint32_t code;
    uint32_t flags;
    int32_t sender_pid;
    uint32_t sender_euid;
    uint64_t data_size;
    uint64_t offsets_size;
    uint64_t data_ptr;
    uint64_t offsets_ptr;
};

struct k_binderfs_dev {
    char name[256];
    uint32_t major;
    uint32_t minor;
};

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int setup_binder_node(char *out, size_t cap) {
    mkdir("/dev/binderfs_bench", 0755);
    if (mount("binder", "/dev/binderfs_bench", "binder", 0, NULL) == 0 || errno == EBUSY) {
        int ctl = open("/dev/binderfs_bench/binder-control", O_RDWR);
        if (ctl >= 0) {
            struct k_binderfs_dev bd;
            memset(&bd, 0, sizeof(bd));
            snprintf(bd.name, sizeof(bd.name), "binder_bench");
            if (ioctl(ctl, BINDER_CTL_ADD, &bd) == 0 || errno == EEXIST) {
                close(ctl);
                snprintf(out, cap, "/dev/binderfs_bench/binder_bench");
                return 0;
            }
            close(ctl);
        }
    }
    const char *cands[] = { "/dev/binderfs/binder", "/dev/binder", NULL };
    for (int i = 0; cands[i]; i++) {
        if (access(cands[i], F_OK) == 0) {
            snprintf(out, cap, "%s", cands[i]);
            return 0;
        }
    }
    return -1;
}

static void ack_refcmd(int fd, uint32_t cmd, const struct k_ptr_cookie *pc) {
    uint8_t wb[4 + sizeof(*pc)];
    memcpy(wb, &cmd, 4);
    memcpy(wb + 4, pc, sizeof(*pc));
    struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, 0, 0, 0 };
    /* A rejected ack (e.g. a wrong command number) must stop the benchmark,
     * not leave the node's reference counts unacknowledged. */
    if (ioctl(fd, BINDER_WRITE_READ, &wr) != 0 || (size_t)wr.write_consumed != sizeof(wb)) {
        fprintf(stderr, "BINDER_BENCH_ACK_FAILED cmd=0x%08x errno=%d consumed=%llu\n",
                cmd, errno, (unsigned long long)wr.write_consumed);
        _exit(5);
    }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    char bpath[128];
    if (setup_binder_node(bpath, sizeof(bpath)) != 0) {
        printf("BINDER_BENCH_UNAVAILABLE errno=%d (%s)\n", errno, strerror(errno));
        return 1;
    }

    int mgr_fd = open(bpath, O_RDWR | O_CLOEXEC);
    if (mgr_fd < 0 || mmap(NULL, 131072, PROT_READ, MAP_SHARED, mgr_fd, 0) == MAP_FAILED ||
        ioctl(mgr_fd, BINDER_SET_CONTEXT_MGR, 0) != 0) {
        printf("BINDER_BENCH_UNAVAILABLE mgr_err=%d (%s)\n", errno, strerror(errno));
        return 1;
    }
    uint32_t enter = BC_ENTER_LOOPER;
    struct k_binder_wr mwr = { 4, 0, (uint64_t)(uintptr_t)&enter, 0, 0, 0 };
    if (ioctl(mgr_fd, BINDER_WRITE_READ, &mwr) != 0) {
        printf("BINDER_BENCH_UNAVAILABLE enter_err=%d\n", errno);
        return 1;
    }

    int reg_p[2], stop_p[2];
    if (pipe(reg_p) != 0 || pipe(stop_p) != 0) return 1;

    /* Fork context service child */
    pid_t srv_pid = fork();
    if (srv_pid == 0) {
        close(mgr_fd);
        close(reg_p[0]);
        close(stop_p[0]);
        close(stop_p[1]);

        int sfd = open(bpath, O_RDWR | O_CLOEXEC);
        if (sfd < 0 || mmap(NULL, 131072, PROT_READ, MAP_SHARED, sfd, 0) == MAP_FAILED) _exit(2);
        struct k_binder_wr ewr = { 4, 0, (uint64_t)(uintptr_t)&enter, 0, 0, 0 };
        ioctl(sfd, BINDER_WRITE_READ, &ewr);

        /* Register handle with mgr */
        struct k_flat_obj obj = { BINDER_TYPE_BINDER, 0x100U, 0x1111ULL, 0x2222ULL };
        uint64_t off0 = 0;
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { 0, 0, 1, 0, 0, 0, sizeof(obj), 8, (uint64_t)(uintptr_t)&obj, (uint64_t)(uintptr_t)&off0 };
        uint8_t txbuf[4 + sizeof(tx)];
        memcpy(txbuf, &tc, 4);
        memcpy(txbuf + 4, &tx, sizeof(tx));

        uint8_t rbuf[512];
        int registered = 0;
        struct k_binder_wr wr = { sizeof(txbuf), 0, (uint64_t)(uintptr_t)txbuf, sizeof(rbuf), 0, (uint64_t)(uintptr_t)rbuf };
        for (int tries = 0; tries < 16 && !registered; tries++) {
            if (ioctl(sfd, BINDER_WRITE_READ, &wr) != 0) _exit(3);
            size_t pos = 0;
            while (pos + 4 <= (size_t)wr.read_consumed) {
                uint32_t code = 0;
                memcpy(&code, rbuf + pos, 4);
                pos += 4;
                if (code == BR_NOOP || code == BR_TRANSACTION_COMPLETE || code == BR_SPAWN_LOOPER || code == BR_OK) continue;
                if (code == BR_ERROR) { pos += 4; continue; }
                if (code == BR_INCREFS && pos + 16 <= (size_t)wr.read_consumed) {
                    struct k_ptr_cookie pc; memcpy(&pc, rbuf + pos, 16); pos += 16;
                    ack_refcmd(sfd, BC_INCREFS_DONE, &pc);
                } else if (code == BR_ACQUIRE && pos + 16 <= (size_t)wr.read_consumed) {
                    struct k_ptr_cookie pc; memcpy(&pc, rbuf + pos, 16); pos += 16;
                    ack_refcmd(sfd, BC_ACQUIRE_DONE, &pc);
                } else if ((code == BR_RELEASE || code == BR_DECREFS) && pos + 16 <= (size_t)wr.read_consumed) {
                    pos += 16;
                } else if (code == BR_REPLY && pos + sizeof(tx) <= (size_t)wr.read_consumed) {
                    struct k_binder_txn rep; memcpy(&rep, rbuf + pos, sizeof(rep)); pos += sizeof(rep);
                    uint32_t fb = BC_FREE_BUFFER; uint64_t fp = rep.data_ptr;
                    uint8_t fbuf[12]; memcpy(fbuf, &fb, 4); memcpy(fbuf + 4, &fp, 8);
                    struct k_binder_wr fwr = { 12, 0, (uint64_t)(uintptr_t)fbuf, 0, 0, 0 };
                    ioctl(sfd, BINDER_WRITE_READ, &fwr);
                    registered = 1;
                }
            }
            wr.write_size = 0; wr.write_consumed = 0; wr.read_consumed = 0;
        }
        if (!registered) _exit(4);
        (void)write(reg_p[1], "R", 1);
        close(reg_p[1]);

        /* Serve PING loops until EXIT (code 101) */
        for (;;) {
            struct k_binder_wr lwr = { 0, 0, 0, sizeof(rbuf), 0, (uint64_t)(uintptr_t)rbuf };
            if (ioctl(sfd, BINDER_WRITE_READ, &lwr) != 0) break;
            size_t pos = 0;
            while (pos + 4 <= (size_t)lwr.read_consumed) {
                uint32_t code = 0;
                memcpy(&code, rbuf + pos, 4);
                pos += 4;
                if (code == BR_NOOP || code == BR_TRANSACTION_COMPLETE || code == BR_SPAWN_LOOPER || code == BR_OK) continue;
                if (code == BR_ERROR) { pos += 4; continue; }
                if (code == BR_INCREFS && pos + 16 <= (size_t)lwr.read_consumed) {
                    struct k_ptr_cookie pc; memcpy(&pc, rbuf + pos, 16); pos += 16;
                    ack_refcmd(sfd, BC_INCREFS_DONE, &pc);
                } else if (code == BR_ACQUIRE && pos + 16 <= (size_t)lwr.read_consumed) {
                    struct k_ptr_cookie pc; memcpy(&pc, rbuf + pos, 16); pos += 16;
                    ack_refcmd(sfd, BC_ACQUIRE_DONE, &pc);
                } else if ((code == BR_RELEASE || code == BR_DECREFS) && pos + 16 <= (size_t)lwr.read_consumed) {
                    pos += 16;
                } else if (code == BR_TRANSACTION && pos + sizeof(tx) <= (size_t)lwr.read_consumed) {
                    struct k_binder_txn rx; memcpy(&rx, rbuf + pos, sizeof(rx)); pos += sizeof(rx);
                    if (rx.code == 99) {
                        uint32_t seqv = 0;
                        if (rx.data_size >= 4) memcpy(&seqv, (const void *)(uintptr_t)rx.data_ptr, 4);
                        uint32_t rc_rep = BC_REPLY;
                        struct k_binder_txn rep_tx = { 0, 0, 0, 0, 0, 0, 4, 0, (uint64_t)(uintptr_t)&seqv, 0 };
                        uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rx.data_ptr;
                        uint8_t wbuf[4 + sizeof(rep_tx) + 12];
                        memcpy(wbuf, &rc_rep, 4);
                        memcpy(wbuf + 4, &rep_tx, sizeof(rep_tx));
                        memcpy(wbuf + 4 + sizeof(rep_tx), &fb_cmd, 4);
                        memcpy(wbuf + 8 + sizeof(rep_tx), &fptr, 8);
                        struct k_binder_wr rwr = { sizeof(wbuf), 0, (uint64_t)(uintptr_t)wbuf, 0, 0, 0 };
                        ioctl(sfd, BINDER_WRITE_READ, &rwr);
                    } else if (rx.code == 101) {
                        uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rx.data_ptr;
                        uint8_t wbuf[12];
                        memcpy(wbuf, &fb_cmd, 4);
                        memcpy(wbuf + 4, &fptr, 8);
                        struct k_binder_wr rwr = { 12, 0, (uint64_t)(uintptr_t)wbuf, 0, 0, 0 };
                        ioctl(sfd, BINDER_WRITE_READ, &rwr);
                        _exit(0);
                    }
                }
            }
        }
        _exit(0);
    }

    close(reg_p[1]);
    /* Mgr receives registration transaction and returns handle */
    uint32_t svc_handle = 0;
    uint8_t rbuf[512];
    for (int tries = 0; tries < 16 && svc_handle == 0; tries++) {
        struct k_binder_wr wr = { 0, 0, 0, sizeof(rbuf), 0, (uint64_t)(uintptr_t)rbuf };
        if (ioctl(mgr_fd, BINDER_WRITE_READ, &wr) != 0) break;
        size_t pos = 0;
        while (pos + 4 <= (size_t)wr.read_consumed) {
            uint32_t code = 0;
            memcpy(&code, rbuf + pos, 4);
            pos += 4;
            if (code == BR_NOOP || code == BR_TRANSACTION_COMPLETE || code == BR_SPAWN_LOOPER || code == BR_OK) continue;
            if (code == BR_ERROR) { pos += 4; continue; }
            if (code == BR_INCREFS || code == BR_ACQUIRE || code == BR_RELEASE || code == BR_DECREFS) { pos += 16; continue; }
            if (code == BR_TRANSACTION && pos + sizeof(struct k_binder_txn) <= (size_t)wr.read_consumed) {
                struct k_binder_txn rx;
                memcpy(&rx, rbuf + pos, sizeof(rx));
                pos += sizeof(rx);
                if (rx.offsets_size >= 8 && rx.data_size >= sizeof(struct k_flat_obj)) {
                    uint64_t o0 = *(const uint64_t *)(uintptr_t)rx.offsets_ptr;
                    struct k_flat_obj fo;
                    memcpy(&fo, (const void *)(uintptr_t)(rx.data_ptr + o0), sizeof(fo));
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
                uint8_t wb[4 + sizeof(rep_tx) + 12];
                memcpy(wb, &rc_rep, 4);
                memcpy(wb + 4, &rep_tx, sizeof(rep_tx));
                memcpy(wb + 4 + sizeof(rep_tx), &fb_cmd, 4);
                memcpy(wb + 8 + sizeof(rep_tx), &fptr, 8);
                struct k_binder_wr awr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, 0, 0, 0 };
                ioctl(mgr_fd, BINDER_WRITE_READ, &awr);
            }
        }
    }

    char ch = 0;
    if (read(reg_p[0], &ch, 1) != 1 || svc_handle == 0) {
        fprintf(stderr, "BINDER_BENCH_REG_FAIL svc_handle=%u\n", svc_handle);
        kill(srv_pid, SIGKILL);
        waitpid(srv_pid, NULL, 0);
        return 1;
    }
    close(reg_p[0]);

    /* Run 20 warmup + 500 PING RTTs using mgr_fd (owner of svc_handle) */
    enum { WARMUP = 20, ITERS = 500 };
    uint64_t rtts[ITERS];
    int ping_ok = 1;
    for (int i = -WARMUP; i < ITERS; i++) {
        uint32_t seq = (uint32_t)(i + 1000), got_seq = 0;
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn tx = { svc_handle, 0, 99, 0, 0, 0, 4, 0, (uint64_t)(uintptr_t)&seq, 0 };
        uint8_t wb[4 + sizeof(tx)], rb[256];
        memcpy(wb, &tc, 4);
        memcpy(wb + 4, &tx, sizeof(tx));

        uint64_t t0 = now_ns();
        int done = 0, fail_rep = 0;
        struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        for (int poll_i = 0; poll_i < 16 && !done && !fail_rep; poll_i++) {
            if (ioctl(mgr_fd, BINDER_WRITE_READ, &wr) != 0) { fail_rep = 1; break; }
            size_t pos = 0;
            while (pos + 4 <= (size_t)wr.read_consumed) {
                uint32_t code = 0;
                memcpy(&code, rb + pos, 4);
                pos += 4;
                if (code == BR_NOOP || code == BR_TRANSACTION_COMPLETE || code == BR_SPAWN_LOOPER || code == BR_OK) continue;
                if (code == BR_ERROR) { pos += 4; continue; }
                if (code == BR_INCREFS || code == BR_ACQUIRE || code == BR_RELEASE || code == BR_DECREFS) { pos += 16; continue; }
                if (code == BR_DEAD_REPLY || code == BR_FAILED_REPLY || code == BR_FROZEN_REPLY) { fail_rep = 1; break; }
                if (code == BR_REPLY && pos + sizeof(tx) <= (size_t)wr.read_consumed) {
                    struct k_binder_txn rep;
                    memcpy(&rep, rb + pos, sizeof(rep));
                    pos += sizeof(rep);
                    if (rep.data_size >= 4) memcpy(&got_seq, (const void *)(uintptr_t)rep.data_ptr, 4);
                    uint32_t fb_cmd = BC_FREE_BUFFER; uint64_t fptr = rep.data_ptr;
                    uint8_t fbuf[12];
                    memcpy(fbuf, &fb_cmd, 4);
                    memcpy(fbuf + 4, &fptr, 8);
                    struct k_binder_wr fwr = { 12, 0, (uint64_t)(uintptr_t)fbuf, 0, 0, 0 };
                    ioctl(mgr_fd, BINDER_WRITE_READ, &fwr);
                    done = 1;
                }
            }
            wr.write_size = 0; wr.write_consumed = 0; wr.read_consumed = 0;
        }
        uint64_t dt = now_ns() - t0;
        if (!done || got_seq != seq) {
            fprintf(stderr, "BINDER_PING_FAIL iter=%d done=%d fail_rep=%d got=%u want=%u\n",
                    i, done, fail_rep, got_seq, seq);
            ping_ok = 0;
            break;
        }
        if (i >= 0) rtts[i] = dt;
    }

    if (ping_ok) {
        qsort(rtts, ITERS, sizeof(uint64_t), cmp_u64);
        double med_us = (double)rtts[ITERS / 2] / 1000.0;
        double p95_us = (double)rtts[(ITERS * 95) / 100] / 1000.0;
        double p99_us = (double)rtts[(ITERS * 99) / 100] / 1000.0;
        printf("BINDER_RTT_US median=%.2f p95=%.2f p99=%.2f iters=%d ok=1\n",
               med_us, p95_us, p99_us, ITERS);
        uint32_t tc = BC_TRANSACTION;
        struct k_binder_txn ex = { svc_handle, 0, 101, 1 /* TF_ONE_WAY */, 0, 0, 0, 0, 0, 0 };
        uint8_t wb[4 + sizeof(ex)], rb[64];
        memcpy(wb, &tc, 4);
        memcpy(wb + 4, &ex, sizeof(ex));
        struct k_binder_wr ewr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, sizeof(rb), 0, (uint64_t)(uintptr_t)rb };
        ioctl(mgr_fd, BINDER_WRITE_READ, &ewr);
    } else {
        printf("BINDER_RTT_US median=0.00 p95=0.00 p99=0.00 iters=0 ok=0\n");
        kill(srv_pid, SIGKILL);
    }
    close(mgr_fd);
    waitpid(srv_pid, NULL, 0);
    return ping_ok ? 0 : 1;
}
