// SPDX-License-Identifier: Apache-2.0
// Rootless live-Android Binder PING_TRANSACTION RTT benchmark.
// Issues synchronous PING_TRANSACTION (0x5f504e47) calls to handle 0 (servicemanager)
// over /dev/binder without needing su or mounting binderfs.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define BINDER_WRITE_READ       0xc0306201UL

#define BC_TRANSACTION          0x40406300U
#define BC_FREE_BUFFER          0x40086303U
#define BC_INCREFS_DONE         0x40106306U
#define BC_ACQUIRE_DONE         0x40106307U

#define BR_ERROR                0x80047200U
#define BR_OK                   0x00007201U
#define BR_REPLY                0x80407203U
#define BR_DEAD_REPLY           0x00007205U
#define BR_TRANSACTION_COMPLETE 0x00007206U
#define BR_INCREFS              0x80107207U
#define BR_ACQUIRE              0x80107208U
#define BR_RELEASE              0x80107209U
#define BR_DECREFS              0x8010720aU
#define BR_NOOP                 0x0000720cU
#define BR_SPAWN_LOOPER         0x0000720dU
#define BR_FAILED_REPLY         0x00007211U
#define BR_FROZEN_REPLY         0x00007212U

#define PING_TRANSACTION        0x5f504e47U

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

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void ack_refcmd(int fd, uint32_t cmd, const struct k_ptr_cookie *pc) {
    uint8_t wb[4 + sizeof(*pc)];
    memcpy(wb, &cmd, 4);
    memcpy(wb + 4, pc, sizeof(*pc));
    struct k_binder_wr wr = { sizeof(wb), 0, (uint64_t)(uintptr_t)wb, 0, 0, 0 };
    (void)ioctl(fd, BINDER_WRITE_READ, &wr);
}

static int do_ping(int fd) {
    uint32_t tc = BC_TRANSACTION;
    struct k_binder_txn tx;
    memset(&tx, 0, sizeof(tx));
    tx.target = 0; /* servicemanager */
    tx.code = PING_TRANSACTION;

    uint8_t wbuf[4 + sizeof(tx)];
    memcpy(wbuf, &tc, 4);
    memcpy(wbuf + 4, &tx, sizeof(tx));

    uint8_t rbuf[512];
    int got_reply = 0;
    struct k_binder_wr wr = {
        sizeof(wbuf), 0, (uint64_t)(uintptr_t)wbuf,
        sizeof(rbuf), 0, (uint64_t)(uintptr_t)rbuf
    };

    for (int tries = 0; tries < 16 && !got_reply; tries++) {
        if (ioctl(fd, BINDER_WRITE_READ, &wr) != 0) {
            return -1;
        }
        size_t pos = 0;
        size_t rcons = (size_t)wr.read_consumed;
        while (pos + 4 <= rcons) {
            uint32_t code = 0;
            memcpy(&code, rbuf + pos, 4);
            pos += 4;
            if (code == BR_NOOP || code == BR_TRANSACTION_COMPLETE || code == BR_SPAWN_LOOPER || code == BR_OK) {
                continue;
            }
            if (code == BR_ERROR) {
                pos += 4;
                return -2;
            }
            if (code == BR_DEAD_REPLY || code == BR_FAILED_REPLY || code == BR_FROZEN_REPLY) {
                return -3;
            }
            if (code == BR_INCREFS && pos + 16 <= rcons) {
                struct k_ptr_cookie pc;
                memcpy(&pc, rbuf + pos, 16);
                pos += 16;
                ack_refcmd(fd, BC_INCREFS_DONE, &pc);
            } else if (code == BR_ACQUIRE && pos + 16 <= rcons) {
                struct k_ptr_cookie pc;
                memcpy(&pc, rbuf + pos, 16);
                pos += 16;
                ack_refcmd(fd, BC_ACQUIRE_DONE, &pc);
            } else if ((code == BR_RELEASE || code == BR_DECREFS) && pos + 16 <= rcons) {
                pos += 16;
            } else if (code == BR_REPLY && pos + sizeof(tx) <= rcons) {
                struct k_binder_txn rep;
                memcpy(&rep, rbuf + pos, sizeof(rep));
                pos += sizeof(rep);
                if (rep.data_ptr != 0) {
                    uint32_t fb = BC_FREE_BUFFER;
                    uint64_t fp = rep.data_ptr;
                    uint8_t fbuf[12];
                    memcpy(fbuf, &fb, 4);
                    memcpy(fbuf + 4, &fp, 8);
                    struct k_binder_wr fwr = { 12, 0, (uint64_t)(uintptr_t)fbuf, 0, 0, 0 };
                    (void)ioctl(fd, BINDER_WRITE_READ, &fwr);
                }
                got_reply = 1;
            } else {
                break;
            }
        }
        wr.write_size = 0;
        wr.write_consumed = 0;
        wr.read_consumed = 0;
    }
    return got_reply ? 0 : -4;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    int iters = (argc > 1) ? atoi(argv[1]) : 500;
    if (iters < 10) iters = 10;
    if (iters > 5000) iters = 5000;

    const char *cands[] = { "/dev/binder", "/dev/binderfs/binder", NULL };
    int fd = -1;
    for (int i = 0; cands[i]; i++) {
        fd = open(cands[i], O_RDWR | O_CLOEXEC);
        if (fd >= 0) break;
    }
    if (fd < 0) {
        printf("BINDER_BENCH_UNAVAILABLE open_err=%d (%s)\n", errno, strerror(errno));
        return 1;
    }
    if (mmap(NULL, 131072, PROT_READ, MAP_SHARED, fd, 0) == MAP_FAILED) {
        printf("BINDER_BENCH_UNAVAILABLE mmap_err=%d (%s)\n", errno, strerror(errno));
        close(fd);
        return 1;
    }

    for (int w = 0; w < 50; w++) {
        int rc = do_ping(fd);
        if (rc != 0) {
            printf("BINDER_BENCH_UNAVAILABLE ping_warmup_err=%d errno=%d\n", rc, errno);
            close(fd);
            return 1;
        }
    }

    uint64_t *lats = (uint64_t *)calloc((size_t)iters, sizeof(uint64_t));
    if (!lats) return 1;
    for (int i = 0; i < iters; i++) {
        uint64_t t0 = now_ns();
        int rc = do_ping(fd);
        uint64_t t1 = now_ns();
        if (rc != 0) {
            printf("BINDER_BENCH_UNAVAILABLE ping_err=%d iter=%d\n", rc, i);
            free(lats);
            close(fd);
            return 1;
        }
        lats[i] = t1 - t0;
    }

    qsort(lats, (size_t)iters, sizeof(uint64_t), cmp_u64);
    double p50 = (double)lats[iters / 2] / 1000.0;
    double p95 = (double)lats[(iters * 95) / 100] / 1000.0;
    double p99 = (double)lats[(iters * 99) / 100] / 1000.0;
    printf("BINDER_RTT_US median=%.2f p95=%.2f p99=%.2f iters=%d ok=1\n", p50, p95, p99, iters);
    free(lats);
    close(fd);
    return 0;
}
