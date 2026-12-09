#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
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

#ifndef PR_SET_VMA
#define PR_SET_VMA 0x53564d41
#endif
#ifndef PR_SET_VMA_ANON_NAME
#define PR_SET_VMA_ANON_NAME 0
#endif

#ifndef MFD_CLOEXEC
#define MFD_CLOEXEC 0x0001U
#endif
#ifndef __NR_memfd_create
#define __NR_memfd_create 279
#endif
#ifndef __NR_sched_setattr
#define __NR_sched_setattr 274
#endif
#ifndef __NR_sched_getattr
#define __NR_sched_getattr 275
#endif
#ifndef __NR_fsetxattr
#define __NR_fsetxattr 7
#endif
#ifndef __NR_fgetxattr
#define __NR_fgetxattr 10
#endif
#ifndef SCHED_FLAG_UTIL_CLAMP_MIN
#define SCHED_FLAG_UTIL_CLAMP_MIN 0x20ULL
#endif
#ifndef SCHED_FLAG_UTIL_CLAMP_MAX
#define SCHED_FLAG_UTIL_CLAMP_MAX 0x40ULL
#endif
#ifndef SO_PEERSEC
#define SO_PEERSEC 31
#endif
#ifndef SO_PASSSEC
#define SO_PASSSEC 34
#endif
#ifndef SCM_SECURITY
#define SCM_SECURITY 3
#endif

#define BINDERFS_SUPER_MAGIC 0x6c6f6f70UL
#define SELINUX_MAGIC        0xf97cff8cUL

#define DMA_HEAP_IOCTL_ALLOC 0xc0184800UL
#define DMA_BUF_IOCTL_SYNC   0x40086200UL
#define DMA_BUF_SYNC_READ    1ULL
#define DMA_BUF_SYNC_WRITE   2ULL
#define DMA_BUF_SYNC_START   0ULL
#define DMA_BUF_SYNC_END     4ULL

#define ASHMEM_SET_NAME       0x41007701UL
#define ASHMEM_GET_NAME       0x81007702UL
#define ASHMEM_SET_SIZE       0x40087703UL
#define ASHMEM_GET_SIZE       0x00007704UL
#define ASHMEM_SET_PROT_MASK  0x40087705UL
#define ASHMEM_GET_PROT_MASK  0x00007706UL
#define ASHMEM_PIN            0x40087707UL
#define ASHMEM_UNPIN          0x40087708UL
#define ASHMEM_GET_PIN_STATUS 0x00007709UL

#define BINDER_CTL_ADD              0xc1086201UL
#define BINDER_WRITE_READ           0xc0306201UL
#define BINDER_SET_MAX_THREADS      0x40046205UL
#define BINDER_SET_CONTEXT_MGR      0x40046207UL
#define BINDER_THREAD_EXIT          0x40046208UL
#define BINDER_VERSION              0xc0046209UL
#define BINDER_SET_CONTEXT_MGR_EXT  0x4018620dUL
#define BINDER_FREEZE               0x400c620eUL
#define BINDER_GET_FROZEN_INFO      0xc00c620fUL

#define BC_TRANSACTION              0x40406300U
#define BC_REPLY                    0x40406301U
#define BC_FREE_BUFFER              0x40086303U
#define BC_ACQUIRE                  0x40046305U
#define BC_ENTER_LOOPER             0x0000630cU
#define BC_REQUEST_DEATH_NOTIF      0x400c630eU
#define BC_DEAD_BINDER_DONE         0x40086310U

#define BR_ERROR                    0x80047200U
#define BR_TRANSACTION              0x80407202U
#define BR_TRANSACTION_SEC_CTX      0x80487202U
#define BR_REPLY                    0x80407203U
#define BR_DEAD_REPLY               0x00007205U
#define BR_TRANSACTION_COMPLETE     0x00007206U
#define BR_ACQUIRE                  0x80107208U
#define BR_INCREFS                  0x80107207U
#define BR_NOOP                     0x0000720cU
#define BR_SPAWN_LOOPER             0x0000720dU
#define BR_DEAD_BINDER              0x8008720fU
#define BR_FAILED_REPLY             0x00007211U
#define BR_FROZEN_REPLY             0x00007212U
#define BR_TRANSACTION_PENDING_FRZ  0x00007214U

#define BINDER_TYPE_BINDER          0x73622a85U
#define BINDER_TYPE_HANDLE          0x73682a85U
#define BINDER_TYPE_FD              0x66642a85U

#define TF_ONE_WAY                  0x01U
#define TF_ACCEPT_FDS               0x10U
#define FLAT_BINDER_FLAG_ACCEPTS_FDS      0x100U
#define FLAT_BINDER_FLAG_TXN_SECURITY_CTX 0x1000U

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

struct dma_heap_allocation_data {
    uint64_t len;
    uint32_t fd;
    uint32_t fd_flags;
    uint64_t heap_flags;
};

struct ashmem_pin {
    uint32_t offset;
    uint32_t len;
};

struct binder_write_read {
    int64_t write_size;
    int64_t write_consumed;
    uint64_t write_buffer;
    int64_t read_size;
    int64_t read_consumed;
    uint64_t read_buffer;
};

struct flat_binder_object {
    uint32_t type;
    uint32_t flags;
    uint64_t binder_or_handle;
    uint64_t cookie;
};

struct binder_transaction_data {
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

struct binder_transaction_data_secctx {
    struct binder_transaction_data transaction_data;
    uint64_t secctx;
};

struct binderfs_device {
    char name[256];
    uint32_t major;
    uint32_t minor;
};

struct binder_freeze_info {
    uint32_t pid;
    uint32_t enable;
    uint32_t timeout_ms;
};

struct binder_frozen_status_info {
    uint32_t pid;
    uint32_t sync_recv;
    uint32_t async_recv;
};

struct __attribute__((packed)) binder_handle_cookie {
    uint32_t handle;
    uint64_t cookie;
};

struct selinux_status_t {
    uint32_t version;
    uint32_t sequence;
    uint32_t enforcing;
    uint32_t policyload;
    uint32_t deny_unknown;
};

static void emit(const char *name, const char *status, const char *detail) {
    printf("ANDROID_CASE %s %s detail=%s\n", name, status, detail ? detail : "");
    fflush(stdout);
}

static int write_str(const char *path, const char *s) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) return -1;
    ssize_t n = write(fd, s, strlen(s));
    int e = errno;
    close(fd);
    errno = e;
    return n >= 0 ? 0 : -1;
}

static int read_str(const char *path, char *buf, size_t cap) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    size_t tot = 0;
    while (tot + 1 < cap) {
        ssize_t r = read(fd, buf + tot, cap - 1 - tot);
        if (r <= 0) break;
        tot += (size_t)r;
    }
    close(fd);
    buf[tot] = '\0';
    return (int)tot;
}

static long long read_proc_nr_switches(pid_t pid) {
    char path[64], buf[4096];
    snprintf(path, sizeof(path), "/proc/%d/sched", pid);
    if (read_str(path, buf, sizeof(buf)) < 0) return -1;
    const char *p = strstr(buf, "nr_switches");
    if (!p) return -1;
    p = strchr(p, ':');
    if (!p) return -1;
    return strtoll(p + 1, NULL, 10);
}

static uint64_t mono_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

/* Helper to push a BC command and write+read on binder */
static int binder_tx_write(int fd, const void *wbuf, size_t wlen, void *rbuf, size_t rcap, int64_t *rcons) {
    struct binder_write_read bwr;
    memset(&bwr, 0, sizeof(bwr));
    bwr.write_size = (int64_t)wlen;
    bwr.write_buffer = (uint64_t)(uintptr_t)wbuf;
    bwr.read_size = (int64_t)rcap;
    bwr.read_buffer = (uint64_t)(uintptr_t)rbuf;
    if (ioctl(fd, BINDER_WRITE_READ, &bwr) < 0) return -1;
    if (rcons) *rcons = bwr.read_consumed;
    return 0;
}

static int binder_free_buf(int fd, uint64_t ptr) {
    uint8_t wb[12];
    uint32_t cmd = BC_FREE_BUFFER;
    memcpy(wb, &cmd, 4);
    memcpy(wb + 4, &ptr, 8);
    return binder_tx_write(fd, wb, sizeof(wb), NULL, 0, NULL);
}

static int binder_acquire_handle(int fd, uint32_t handle) {
    uint8_t wb[8];
    uint32_t cmd = BC_ACQUIRE;
    memcpy(wb, &cmd, 4);
    memcpy(wb + 4, &handle, 4);
    return binder_tx_write(fd, wb, sizeof(wb), NULL, 0, NULL);
}

static int binder_send_txn_or_reply(int fd, int is_reply, uint64_t target, uint32_t code,
                                    uint32_t flags, const void *data, size_t dlen,
                                    const uint64_t *offs, size_t n_offs,
                                    void *rbuf, size_t rcap, int64_t *rcons) {
    uint8_t wb[4 + sizeof(struct binder_transaction_data)];
    uint32_t cmd = is_reply ? BC_REPLY : BC_TRANSACTION;
    struct binder_transaction_data tr;
    memset(&tr, 0, sizeof(tr));
    tr.target = target;
    tr.code = code;
    tr.flags = flags;
    tr.data_size = dlen;
    tr.offsets_size = n_offs * sizeof(uint64_t);
    tr.data_ptr = (uint64_t)(uintptr_t)data;
    tr.offsets_ptr = (uint64_t)(uintptr_t)offs;
    memcpy(wb, &cmd, 4);
    memcpy(wb + 4, &tr, sizeof(tr));
    return binder_tx_write(fd, wb, sizeof(wb), rbuf, rcap, rcons);
}

/* Parse next BR_* reply/complete from buffer until target reply or transaction arrives. */
static uint32_t parse_br_stream(const uint8_t *buf, int64_t len, struct binder_transaction_data_secctx *out_tr,
                                uint64_t *out_cookie, int *got_tr, int *got_secctx) {
    int64_t pos = 0;
    uint32_t last_code = 0;
    if (got_tr) *got_tr = 0;
    if (got_secctx) *got_secctx = 0;
    while (pos + 4 <= len) {
        uint32_t cmd = 0;
        memcpy(&cmd, buf + pos, 4);
        pos += 4;
        last_code = cmd;
        if (cmd == BR_NOOP || cmd == BR_TRANSACTION_COMPLETE || cmd == BR_DEAD_REPLY
            || cmd == BR_FAILED_REPLY || cmd == BR_FROZEN_REPLY
            || cmd == BR_TRANSACTION_PENDING_FRZ || cmd == BR_SPAWN_LOOPER) {
            continue;
        } else if (cmd == BR_ERROR) {
            if (pos + 4 <= len) pos += 4;
        } else if (cmd == BR_INCREFS || cmd == BR_ACQUIRE || cmd == 0x80107209U || cmd == 0x8010720aU) {
            if (pos + 16 <= len) pos += 16;
        } else if (cmd == BR_DEAD_BINDER || cmd == 0x80087210U) {
            if (pos + 8 <= len) {
                if (out_cookie) memcpy(out_cookie, buf + pos, 8);
                pos += 8;
            }
            return cmd;
        } else if (cmd == BR_TRANSACTION || cmd == BR_REPLY) {
            if (pos + (int64_t)sizeof(struct binder_transaction_data) <= len) {
                if (out_tr) {
                    memset(out_tr, 0, sizeof(*out_tr));
                    memcpy(&out_tr->transaction_data, buf + pos, sizeof(struct binder_transaction_data));
                }
                if (got_tr) *got_tr = 1;
                pos += (int64_t)sizeof(struct binder_transaction_data);
                return cmd;
            }
            break;
        } else if (cmd == BR_TRANSACTION_SEC_CTX) {
            if (pos + (int64_t)sizeof(struct binder_transaction_data_secctx) <= len) {
                if (out_tr) memcpy(out_tr, buf + pos, sizeof(struct binder_transaction_data_secctx));
                if (got_tr) *got_tr = 1;
                if (got_secctx) *got_secctx = 1;
                pos += (int64_t)sizeof(struct binder_transaction_data_secctx);
                return cmd;
            }
            break;
        } else {
            break;
        }
    }
    return last_code;
}

/* Case 1: PR_SET_VMA_ANON_NAME */
static void test_pr_set_vma_anon_name(void) {
    char *p = mmap(NULL, 4 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { emit("pr_set_vma_anon_name", "FAIL", "mmap"); return; }
    if (prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)p, 4 * 4096UL, (unsigned long)"dalvik-heap") != 0) {
        emit("pr_set_vma_anon_name", "FAIL", "prctl set");
        munmap(p, 4 * 4096);
        return;
    }
    char maps[65536];
    read_str("/proc/self/maps", maps, sizeof(maps));
    int ok1 = strstr(maps, "[anon:dalvik-heap]") != NULL;
    char smaps[65536];
    read_str("/proc/self/smaps", smaps, sizeof(smaps));
    int ok2 = strstr(smaps, "[anon:dalvik-heap]") != NULL;

    /* Split sub-range */
    if (prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)(p + 4096), 4096UL, (unsigned long)"sub-split") != 0) {
        emit("pr_set_vma_anon_name", "FAIL", "sub-split");
        munmap(p, 4 * 4096);
        return;
    }
    read_str("/proc/self/maps", maps, sizeof(maps));
    int ok3 = strstr(maps, "[anon:dalvik-heap]") != NULL && strstr(maps, "[anon:sub-split]") != NULL;

    /* Invalid characters & overlength */
    int bad1 = prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)p, 4096UL, (unsigned long)"bad[name]");
    int e1 = errno;
    char longname[84];
    memset(longname, 'a', 80);
    longname[80] = '\0';
    int bad2 = prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)p, 4096UL, (unsigned long)longname);
    int e2 = errno;
    int ok_inv = (bad1 == -1 && e1 == EINVAL && bad2 == -1 && e2 == EINVAL);

    /* Clear with NULL */
    int ok_clr = prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)(p + 4096), 4096UL, 0UL) == 0;
    read_str("/proc/self/maps", maps, sizeof(maps));
    ok_clr = ok_clr && strstr(maps, "[anon:sub-split]") == NULL;
    munmap(p, 4 * 4096);

    /* Anon shmem via MAP_SHARED | MAP_ANONYMOUS (/dev/zero (deleted)) */
    int ok_shm = 0;
    {
        void *mp = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        if (mp != MAP_FAILED) {
            if (prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)mp, 4096UL, (unsigned long)"ashmem-buf") == 0) {
                read_str("/proc/self/maps", maps, sizeof(maps));
                ok_shm = strstr(maps, "[anon_shmem:ashmem-buf]") != NULL;
            }
            munmap(mp, 4096);
        }
    }

    char det[128];
    snprintf(det, sizeof(det), "ok1=%d ok2=%d ok3=%d inv=%d clr=%d shm=%d", ok1, ok2, ok3, ok_inv, ok_clr, ok_shm);
    emit("pr_set_vma_anon_name", (ok1 && ok2 && ok3 && ok_inv && ok_clr && ok_shm) ? "PASS" : "FAIL", det);
}

/* Case 2: /dev/dma_heap/system + sync + SCM_RIGHTS share */
static void test_dma_heap_system_and_sync(void) {
    int hfd = open("/dev/dma_heap/system", O_RDWR);
    if (hfd < 0) { emit("dma_heap_system_and_sync", "FAIL", "open dma_heap"); return; }
    struct dma_heap_allocation_data alloc;
    memset(&alloc, 0, sizeof(alloc));
    alloc.len = 65536;
    alloc.fd_flags = O_RDWR | O_CLOEXEC;
    if (ioctl(hfd, DMA_HEAP_IOCTL_ALLOC, &alloc) < 0) {
        emit("dma_heap_system_and_sync", "FAIL", "ioctl alloc");
        close(hfd);
        return;
    }
    int dmabuf_fd = (int)alloc.fd;
    off_t sz = lseek(dmabuf_fd, 0, SEEK_END);
    uint64_t sync_f = DMA_BUF_SYNC_START | DMA_BUF_SYNC_WRITE;
    int s1 = ioctl(dmabuf_fd, DMA_BUF_IOCTL_SYNC, &sync_f);
    volatile uint64_t *mem = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_SHARED, dmabuf_fd, 0);
    if (mem == MAP_FAILED) {
        emit("dma_heap_system_and_sync", "FAIL", "mmap dmabuf");
        close(dmabuf_fd); close(hfd); return;
    }
    mem[0] = 0xDEADBEEF5A5AA5A5ULL;
    sync_f = DMA_BUF_SYNC_END | DMA_BUF_SYNC_WRITE;
    int s2 = ioctl(dmabuf_fd, DMA_BUF_IOCTL_SYNC, &sync_f);

    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) < 0) {
        emit("dma_heap_system_and_sync", "FAIL", "socketpair");
        munmap((void *)mem, 65536); close(dmabuf_fd); close(hfd); return;
    }
    pid_t ch = fork();
    if (ch == 0) {
        close(sv[0]);
        char data_b[4];
        char cbuf[CMSG_SPACE(sizeof(int))];
        struct iovec iov = { data_b, 1 };
        struct msghdr msg;
        memset(&msg, 0, sizeof(msg));
        msg.msg_iov = &iov;
        msg.msg_iovlen = 1;
        msg.msg_control = cbuf;
        msg.msg_controllen = sizeof(cbuf);
        int ok = 0;
        if (recvmsg(sv[1], &msg, 0) > 0) {
            struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
            if (cm && cm->cmsg_type == SCM_RIGHTS) {
                int rfd = -1;
                memcpy(&rfd, CMSG_DATA(cm), sizeof(int));
                volatile uint64_t *cmem = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_SHARED, rfd, 0);
                if (cmem != MAP_FAILED && cmem[0] == 0xDEADBEEF5A5AA5A5ULL) {
                    cmem[1] = 0xCAFEBABE12345678ULL;
                    ok = 1;
                }
                if (cmem != MAP_FAILED) munmap((void *)cmem, 65536);
                close(rfd);
            }
        }
        close(sv[1]);
        _exit(ok ? 0 : 1);
    }
    close(sv[1]);
    char data_b[1] = { 'X' };
    char cbuf[CMSG_SPACE(sizeof(int))];
    memset(cbuf, 0, sizeof(cbuf));
    struct iovec iov = { data_b, 1 };
    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = cbuf;
    msg.msg_controllen = sizeof(cbuf);
    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    cm->cmsg_level = SOL_SOCKET;
    cm->cmsg_type = SCM_RIGHTS;
    cm->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(cm), &dmabuf_fd, sizeof(int));
    sendmsg(sv[0], &msg, 0);
    int st = 0;
    waitpid(ch, &st, 0);
    close(sv[0]);
    uint64_t reply = mem[1];
    munmap((void *)mem, 65536);
    close(dmabuf_fd);
    close(hfd);

    int pass = (sz == 65536 && s1 == 0 && s2 == 0 && WIFEXITED(st) && WEXITSTATUS(st) == 0 && reply == 0xCAFEBABE12345678ULL);
    char det[128];
    snprintf(det, sizeof(det), "sz=%lld reply=0x%llx", (long long)sz, (unsigned long long)reply);
    emit("dma_heap_system_and_sync", pass ? "PASS" : "FAIL", det);
}

/* Case 3: /dev/ashmem compat */
static void test_ashmem_compat(void) {
    int fd = open("/dev/ashmem", O_RDWR);
    if (fd < 0) { emit("ashmem_compat", "FAIL", "open ashmem"); return; }
    char nm[256] = "levia-ashmem";
    int r1 = ioctl(fd, ASHMEM_SET_NAME, nm);
    int r2 = ioctl(fd, ASHMEM_SET_SIZE, 8192UL);
    long gsz = ioctl(fd, ASHMEM_GET_SIZE, 0);
    void *mp = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    int ok_rw = 0;
    if (mp != MAP_FAILED) {
        memset(mp, 0x5A, 8192);
        ok_rw = (((uint8_t *)mp)[4096] == 0x5A);
        munmap(mp, 8192);
    }
    struct ashmem_pin pin = { 0, 4096 };
    int u1 = ioctl(fd, ASHMEM_UNPIN, &pin);
    int st1 = ioctl(fd, ASHMEM_GET_PIN_STATUS, &pin); /* 0 = UNPINNED */
    int p1 = ioctl(fd, ASHMEM_PIN, &pin);
    int st2 = ioctl(fd, ASHMEM_GET_PIN_STATUS, &pin); /* 1 = PINNED */
    int pm = ioctl(fd, ASHMEM_SET_PROT_MASK, (unsigned long)PROT_READ);
    void *bad = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    int prot_blk = (bad == MAP_FAILED);
    if (bad != MAP_FAILED) munmap(bad, 8192);
    close(fd);
    int pass = (r1 == 0 && r2 == 0 && gsz == 8192 && ok_rw && u1 == 0 && st1 == 0 && p1 == 0 && st2 == 1 && pm == 0 && prot_blk);
    char det[128];
    snprintf(det, sizeof(det), "gsz=%ld st1=%d st2=%d prot_blk=%d", gsz, st1, st2, prot_blk);
    emit("ashmem_compat", pass ? "PASS" : "FAIL", det);
}

/* Case 4: binderfs mount + BINDER_CTL_ADD */
static void test_binderfs_mount_and_ctl_add(void) {
    mkdir("/tmp/binderfs", 0755);
    if (mount("binder", "/tmp/binderfs", "binder", 0, NULL) != 0 && errno != EBUSY) {
        emit("binderfs_mount_and_ctl_add", "FAIL", "mount binder");
        return;
    }
    struct statfs sf;
    if (statfs("/tmp/binderfs", &sf) != 0 || (unsigned long)sf.f_type != BINDERFS_SUPER_MAGIC) {
        emit("binderfs_mount_and_ctl_add", "FAIL", "statfs magic");
        return;
    }
    int ctl = open("/tmp/binderfs/binder-control", O_RDWR);
    if (ctl < 0) { emit("binderfs_mount_and_ctl_add", "FAIL", "open control"); return; }
    struct binderfs_device dev;
    memset(&dev, 0, sizeof(dev));
    snprintf(dev.name, sizeof(dev.name), "testbinder");
    if (ioctl(ctl, BINDER_CTL_ADD, &dev) != 0) {
        emit("binderfs_mount_and_ctl_add", "FAIL", "BINDER_CTL_ADD");
        close(ctl); return;
    }
    close(ctl);
    int bfd = open("/tmp/binderfs/testbinder", O_RDWR);
    int ver = 0;
    int rok = (bfd >= 0 && ioctl(bfd, BINDER_VERSION, &ver) == 0 && ver == 8);
    if (bfd >= 0) close(bfd);
    char det[96];
    snprintf(det, sizeof(det), "magic=0x%lx ver=%d minor=%u", (unsigned long)sf.f_type, ver, dev.minor);
    emit("binderfs_mount_and_ctl_add", rok ? "PASS" : "FAIL", det);
}

/* Case 5: ServiceManager + Client + FD passing + BR_TRANSACTION_SEC_CTX */
static void test_binder_servicemanager_ipc_and_fds(void) {
    int p_mgr[2], p_svc[2];
    pipe(p_mgr); pipe(p_svc);
    pid_t mgr = fork();
    if (mgr == 0) {
        close(p_mgr[0]);
        int bfd = open("/dev/binder", O_RDWR);
        void *map = mmap(NULL, 128 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
        struct flat_binder_object mgr_obj;
        memset(&mgr_obj, 0, sizeof(mgr_obj));
        mgr_obj.flags = FLAT_BINDER_FLAG_ACCEPTS_FDS | FLAT_BINDER_FLAG_TXN_SECURITY_CTX;
        ioctl(bfd, BINDER_SET_CONTEXT_MGR_EXT, &mgr_obj);
        uint32_t ent = BC_ENTER_LOOPER;
        binder_tx_write(bfd, &ent, 4, NULL, 0, NULL);
        write(p_mgr[1], "R", 1);
        close(p_mgr[1]);

        uint64_t svc_handle = 0;
        int saw_secctx = 0;
        for (int iter = 0; iter < 16; iter++) {
            uint8_t rb[1024];
            int64_t rcons = 0;
            if (binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons) < 0) break;
            struct binder_transaction_data_secctx tr;
            int got_tr = 0, got_sc = 0;
            uint32_t br = parse_br_stream(rb, rcons, &tr, NULL, &got_tr, &got_sc);
            if (!got_tr || (br != BR_TRANSACTION && br != BR_TRANSACTION_SEC_CTX)) continue;
            if (got_sc && tr.secctx != 0 && strcmp((const char *)(uintptr_t)tr.secctx, "u:r:kernel:s0") == 0) {
                saw_secctx = 1;
            }
            if (tr.transaction_data.code == 1 && tr.transaction_data.offsets_size >= 8) {
                /* ADD_SERVICE carrying BINDER_TYPE_HANDLE */
                const uint64_t *offs = (const uint64_t *)(uintptr_t)tr.transaction_data.offsets_ptr;
                const struct flat_binder_object *fbo = (const struct flat_binder_object *)((const uint8_t *)(uintptr_t)tr.transaction_data.data_ptr + offs[0]);
                svc_handle = fbo->binder_or_handle;
                binder_acquire_handle(bfd, (uint32_t)svc_handle);
                uint32_t ok_code = 0x4F4B;
                binder_send_txn_or_reply(bfd, 1, 0, 0, 0, &ok_code, 4, NULL, 0, NULL, 0, NULL);
                binder_free_buf(bfd, tr.transaction_data.data_ptr);
            } else if (tr.transaction_data.code == 2) {
                /* GET_SERVICE -> return BINDER_TYPE_HANDLE for svc_handle */
                struct flat_binder_object ret_obj;
                memset(&ret_obj, 0, sizeof(ret_obj));
                ret_obj.type = BINDER_TYPE_HANDLE;
                ret_obj.flags = FLAT_BINDER_FLAG_ACCEPTS_FDS;
                ret_obj.binder_or_handle = svc_handle;
                uint64_t roff = 0;
                binder_send_txn_or_reply(bfd, 1, 0, 0, 0, &ret_obj, sizeof(ret_obj), &roff, 1, NULL, 0, NULL);
                binder_free_buf(bfd, tr.transaction_data.data_ptr);
                break;
            }
        }
        munmap(map, 128 * 1024);
        close(bfd);
        _exit(saw_secctx ? 0 : 2);
    }
    close(p_mgr[1]);
    char c = 0;
    read(p_mgr[0], &c, 1);
    close(p_mgr[0]);

    pid_t svc = fork();
    if (svc == 0) {
        close(p_svc[0]);
        int bfd = open("/dev/binder", O_RDWR);
        void *map = mmap(NULL, 128 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
        uint32_t ent = BC_ENTER_LOOPER;
        binder_tx_write(bfd, &ent, 4, NULL, 0, NULL);

        /* Register our binder node 0x1111 with handle 0 */
        struct flat_binder_object obj;
        memset(&obj, 0, sizeof(obj));
        obj.type = BINDER_TYPE_BINDER;
        obj.flags = FLAT_BINDER_FLAG_ACCEPTS_FDS;
        obj.binder_or_handle = 0x1111ULL;
        obj.cookie = 0x2222ULL;
        uint64_t off0 = 0;
        uint8_t rb[1024];
        int64_t rcons = 0;
        binder_send_txn_or_reply(bfd, 0, 0, 1, TF_ACCEPT_FDS, &obj, sizeof(obj), &off0, 1, rb, sizeof(rb), &rcons);
        struct binder_transaction_data_secctx rep;
        int gtr = 0;
        uint32_t br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
        while (br != BR_REPLY) {
            binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
            br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
        }
        binder_free_buf(bfd, rep.transaction_data.data_ptr);
        write(p_svc[1], "S", 1);
        close(p_svc[1]);

        /* Wait for client call carrying BINDER_TYPE_FD */
        int fd_ok = 0;
        for (int iter = 0; iter < 8; iter++) {
            binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
            struct binder_transaction_data_secctx ctr;
            int got = 0;
            br = parse_br_stream(rb, rcons, &ctr, NULL, &got, NULL);
            if (got && br == BR_TRANSACTION && ctr.transaction_data.code == 42) {
                const uint64_t *offs = (const uint64_t *)(uintptr_t)ctr.transaction_data.offsets_ptr;
                const struct flat_binder_object *fbo = (const struct flat_binder_object *)((const uint8_t *)(uintptr_t)ctr.transaction_data.data_ptr + offs[0]);
                int rx_fd = (int)fbo->binder_or_handle;
                uint64_t *dm = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, rx_fd, 0);
                if (dm != MAP_FAILED && dm[0] == 0xAA55112233445566ULL) {
                    dm[1] = 0x778899AABBCCDDEEULL;
                    fd_ok = 1;
                }
                if (dm != MAP_FAILED) munmap(dm, 4096);
                close(rx_fd);
                uint32_t ack = 0xACEDU;
                binder_send_txn_or_reply(bfd, 1, 0, 0, 0, &ack, 4, NULL, 0, NULL, 0, NULL);
                binder_free_buf(bfd, ctr.transaction_data.data_ptr);
                break;
            }
        }
        munmap(map, 128 * 1024);
        close(bfd);
        _exit(fd_ok ? 0 : 3);
    }
    close(p_svc[1]);
    read(p_svc[0], &c, 1);
    close(p_svc[0]);

    /* Client */
    int bfd = open("/dev/binder", O_RDWR);
    void *map = mmap(NULL, 128 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
    uint8_t rb[1024];
    int64_t rcons = 0;
    uint32_t q = 99;
    binder_send_txn_or_reply(bfd, 0, 0, 2, 0, &q, 4, NULL, 0, rb, sizeof(rb), &rcons);
    struct binder_transaction_data_secctx rep;
    int gtr = 0;
    uint32_t br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
    while (br != BR_REPLY) {
        binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
        br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
    }
    const uint64_t *offs = (const uint64_t *)(uintptr_t)rep.transaction_data.offsets_ptr;
    const struct flat_binder_object *got_h = (const struct flat_binder_object *)((const uint8_t *)(uintptr_t)rep.transaction_data.data_ptr + offs[0]);
    uint64_t shandle = got_h->binder_or_handle;
    binder_acquire_handle(bfd, (uint32_t)shandle);
    binder_free_buf(bfd, rep.transaction_data.data_ptr);

    /* Allocate dma_heap fd, pass to service via BINDER_TYPE_FD */
    int hfd = open("/dev/dma_heap/system", O_RDWR);
    struct dma_heap_allocation_data ha = { 4096, 0, O_RDWR | O_CLOEXEC, 0 };
    ioctl(hfd, DMA_HEAP_IOCTL_ALLOC, &ha);
    uint64_t *dm = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, (int)ha.fd, 0);
    dm[0] = 0xAA55112233445566ULL;

    struct flat_binder_object fd_obj;
    memset(&fd_obj, 0, sizeof(fd_obj));
    fd_obj.type = BINDER_TYPE_FD;
    fd_obj.flags = FLAT_BINDER_FLAG_ACCEPTS_FDS;
    fd_obj.binder_or_handle = (uint64_t)ha.fd;
    uint64_t fdoff = 0;
    binder_send_txn_or_reply(bfd, 0, shandle, 42, TF_ACCEPT_FDS, &fd_obj, sizeof(fd_obj), &fdoff, 1, rb, sizeof(rb), &rcons);
    br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
    while (br != BR_REPLY) {
        binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
        br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
    }
    uint32_t svc_ack = 0;
    if (rep.transaction_data.data_size >= 4) memcpy(&svc_ack, (void *)(uintptr_t)rep.transaction_data.data_ptr, 4);
    binder_free_buf(bfd, rep.transaction_data.data_ptr);

    int st_mgr = 0, st_svc = 0;
    waitpid(mgr, &st_mgr, 0);
    waitpid(svc, &st_svc, 0);
    uint64_t dm1 = dm[1];
    int pass = (WIFEXITED(st_mgr) && WEXITSTATUS(st_mgr) == 0
                && WIFEXITED(st_svc) && WEXITSTATUS(st_svc) == 0
                && svc_ack == 0xACED && dm1 == 0x778899AABBCCDDEEULL);
    munmap(dm, 4096); close((int)ha.fd); close(hfd);
    munmap(map, 128 * 1024); close(bfd);
    char det[96];
    snprintf(det, sizeof(det), "mgr=%d svc=%d ack=0x%x dm1=0x%llx", WEXITSTATUS(st_mgr), WEXITSTATUS(st_svc), svc_ack, (unsigned long long)dm1);
    emit("binder_servicemanager_ipc_and_fds", pass ? "PASS" : "FAIL", det);
}

/* Case 6: Death notification */
static void test_binder_death_notification(void) {
    int p1[2], p2[2];
    pipe(p1); pipe(p2);
    pid_t ch = fork();
    if (ch == 0) {
        close(p1[1]); close(p2[0]);
        char c; read(p1[0], &c, 1);
        int bfd = open("/dev/hwbinder", O_RDWR);
        void *map = mmap(NULL, 64 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
        (void)map;
        struct flat_binder_object obj = { BINDER_TYPE_BINDER, 0, 0x3333ULL, 0x4444ULL };
        uint64_t off0 = 0;
        uint8_t rb[512];
        int64_t rcons = 0;
        binder_send_txn_or_reply(bfd, 0, 0, 1, 0, &obj, sizeof(obj), &off0, 1, rb, sizeof(rb), &rcons);
        struct binder_transaction_data_secctx rep;
        int g = 0;
        uint32_t br = parse_br_stream(rb, rcons, &rep, NULL, &g, NULL);
        while (br != BR_REPLY) {
            binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
            br = parse_br_stream(rb, rcons, &rep, NULL, &g, NULL);
        }
        binder_free_buf(bfd, rep.transaction_data.data_ptr);
        /* Wait until parent registers death notification, then exit */
        read(p1[0], &c, 1);
        _exit(0);
    }
    close(p1[0]); close(p2[1]);
    int bfd = open("/dev/hwbinder", O_RDWR);
    void *map = mmap(NULL, 64 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
    uint32_t zero = 0;
    ioctl(bfd, BINDER_SET_CONTEXT_MGR, &zero);
    uint32_t ent = BC_ENTER_LOOPER;
    binder_tx_write(bfd, &ent, 4, NULL, 0, NULL);
    write(p1[1], "1", 1);

    uint8_t rb[512];
    int64_t rcons = 0;
    struct binder_transaction_data_secctx tr;
    int gtr = 0;
    while (!gtr) {
        binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
        parse_br_stream(rb, rcons, &tr, NULL, &gtr, NULL);
    }
    const uint64_t *offs = (const uint64_t *)(uintptr_t)tr.transaction_data.offsets_ptr;
    const struct flat_binder_object *fbo = (const struct flat_binder_object *)((const uint8_t *)(uintptr_t)tr.transaction_data.data_ptr + offs[0]);
    uint32_t h = (uint32_t)fbo->binder_or_handle;
    binder_acquire_handle(bfd, h);
    binder_send_txn_or_reply(bfd, 1, 0, 0, 0, &zero, 4, NULL, 0, NULL, 0, NULL);
    binder_free_buf(bfd, tr.transaction_data.data_ptr);

    uint8_t dwb[16];
    uint32_t rcmd = BC_REQUEST_DEATH_NOTIF;
    struct binder_handle_cookie hc = { h, 0x123456789ABCDEF0ULL };
    memcpy(dwb, &rcmd, 4);
    memcpy(dwb + 4, &hc, 12);
    binder_tx_write(bfd, dwb, 16, NULL, 0, NULL);

    /* Tell child to die */
    write(p1[1], "K", 1);
    close(p1[1]);
    int st = 0;
    waitpid(ch, &st, 0);

    uint64_t dead_cookie = 0;
    uint32_t dbr = 0;
    for (int iter = 0; iter < 8; iter++) {
        binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
        dbr = parse_br_stream(rb, rcons, NULL, &dead_cookie, NULL, NULL);
        if (dbr == BR_DEAD_BINDER) break;
    }
    uint8_t doneb[12];
    uint32_t dcmd = BC_DEAD_BINDER_DONE;
    memcpy(doneb, &dcmd, 4);
    memcpy(doneb + 4, &dead_cookie, 8);
    binder_tx_write(bfd, doneb, 12, NULL, 0, NULL);
    close(p2[0]);
    munmap(map, 64 * 1024); close(bfd);

    int pass = (dbr == BR_DEAD_BINDER && dead_cookie == 0x123456789ABCDEF0ULL);
    char det[96];
    snprintf(det, sizeof(det), "br=0x%x cookie=0x%llx", dbr, (unsigned long long)dead_cookie);
    emit("binder_death_notification", pass ? "PASS" : "FAIL", det);
}

/* Case 7: BINDER_FREEZE + zero wakeup while frozen */
static void test_binder_freeze_and_cgroup(void) {
    int p1[2];
    pipe(p1);
    pid_t srv = fork();
    if (srv == 0) {
        close(p1[0]);
        int bfd = open("/dev/vndbinder", O_RDWR);
        void *map = mmap(NULL, 64 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
        uint32_t z = 0;
        ioctl(bfd, BINDER_SET_CONTEXT_MGR, &z);
        uint32_t ent = BC_ENTER_LOOPER;
        binder_tx_write(bfd, &ent, 4, NULL, 0, NULL);
        write(p1[1], "R", 1);
        close(p1[1]);
        uint8_t rb[512];
        int64_t rcons = 0;
        int got_async = 0;
        for (int iter = 0; iter < 12; iter++) {
            if (binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons) < 0) break;
            struct binder_transaction_data_secctx tr;
            int gtr = 0;
            uint32_t br = parse_br_stream(rb, rcons, &tr, NULL, &gtr, NULL);
            if (gtr && br == BR_TRANSACTION) {
                binder_free_buf(bfd, tr.transaction_data.data_ptr);
                if (tr.transaction_data.code == 77) { got_async = 1; break; }
            }
        }
        munmap(map, 64 * 1024); close(bfd);
        _exit(got_async ? 0 : 4);
    }
    close(p1[1]);
    char c; read(p1[0], &c, 1); close(p1[0]);
    usleep(30000); /* let server sleep inside BINDER_WRITE_READ */

    int bfd = open("/dev/vndbinder", O_RDWR);
    void *map = mmap(NULL, 64 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
    struct binder_freeze_info fi = { (uint32_t)srv, 1, 100 };
    int rfz = ioctl(bfd, BINDER_FREEZE, &fi);
    long long sw1 = read_proc_nr_switches(srv);

    uint8_t rb[512];
    int64_t rcons = 0;
    uint32_t d = 1;
    /* Sync txn -> BR_FROZEN_REPLY */
    binder_send_txn_or_reply(bfd, 0, 0, 76, 0, &d, 4, NULL, 0, rb, sizeof(rb), &rcons);
    uint32_t br_sync = parse_br_stream(rb, rcons, NULL, NULL, NULL, NULL);
    /* Oneway txn -> BR_TRANSACTION_PENDING_FROZEN */
    binder_send_txn_or_reply(bfd, 0, 0, 77, TF_ONE_WAY, &d, 4, NULL, 0, rb, sizeof(rb), &rcons);
    uint32_t br_async = parse_br_stream(rb, rcons, NULL, NULL, NULL, NULL);

    usleep(50000);
    long long sw2 = read_proc_nr_switches(srv);

    struct binder_frozen_status_info fsi = { (uint32_t)srv, 0, 0 };
    ioctl(bfd, BINDER_GET_FROZEN_INFO, &fsi);

    /* Unfreeze -> queued oneway delivers to server */
    fi.enable = 0;
    ioctl(bfd, BINDER_FREEZE, &fi);

    int st = 0;
    waitpid(srv, &st, 0);
    munmap(map, 64 * 1024); close(bfd);

    int pass = (rfz == 0 && br_sync == BR_FROZEN_REPLY && br_async == BR_TRANSACTION_PENDING_FRZ
                && sw1 >= 0 && sw2 == sw1 && fsi.sync_recv == 1 && fsi.async_recv == 1
                && WIFEXITED(st) && WEXITSTATUS(st) == 0);
    char det[128];
    snprintf(det, sizeof(det), "sync=0x%x async=0x%x sw=%lld->%lld info=%u/%u st=%d",
             br_sync, br_async, sw1, sw2, fsi.sync_recv, fsi.async_recv, WEXITSTATUS(st));
    emit("binder_freeze_and_cgroup", pass ? "PASS" : "FAIL", det);
}

/* Case 8: Binder PI + uclamp inheritance + BIG core steering + tracepoint */
static void test_binder_pi_uclamp_inheritance(void) {
    /* Create isolated binderfs node for PI test */
    int ctl = open("/tmp/binderfs/binder-control", O_RDWR);
    if (ctl < 0) { emit("binder_pi_uclamp_inheritance", "FAIL", "no binder-control"); return; }
    struct binderfs_device dev;
    memset(&dev, 0, sizeof(dev));
    snprintf(dev.name, sizeof(dev.name), "pibinder");
    ioctl(ctl, BINDER_CTL_ADD, &dev);
    close(ctl);

    /* Enable binder_transaction tracepoint */
    mkdir("/sys/kernel/tracing", 0755);
    mount("tracefs", "/sys/kernel/tracing", "tracefs", 0, NULL);
    write_str("/sys/kernel/tracing/events/binder/binder_transaction/enable", "1");
    write_str("/sys/kernel/tracing/tracing_on", "1");

    int p_srv[2];
    pipe(p_srv);
    pid_t srv = fork();
    if (srv == 0) {
        close(p_srv[0]);
        /* Start server with low uclamp_min=0 uclamp_max=256 on LITTLE CPU */
        struct k_sched_attr sa;
        memset(&sa, 0, sizeof(sa));
        sa.size = sizeof(sa);
        sa.sched_flags = SCHED_FLAG_UTIL_CLAMP_MIN | SCHED_FLAG_UTIL_CLAMP_MAX;
        sa.sched_util_min = 0;
        sa.sched_util_max = 256;
        syscall(__NR_sched_setattr, 0, &sa, 0);

        int bfd = open("/tmp/binderfs/pibinder", O_RDWR);
        void *map = mmap(NULL, 128 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
        uint32_t z = 0;
        ioctl(bfd, BINDER_SET_CONTEXT_MGR, &z);
        uint32_t ent = BC_ENTER_LOOPER;
        binder_tx_write(bfd, &ent, 4, NULL, 0, NULL);
        write(p_srv[1], "R", 1);
        close(p_srv[1]);

        uint32_t seen_max_umin = 0;
        int restored = 0;
        uint8_t rb[512];
        int64_t rcons = 0;
        for (int i = 0; i < 200; i++) {
            struct binder_transaction_data_secctx tr;
            int gtr = 0;
            while (!gtr) {
                if (binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons) < 0) goto out_srv;
                parse_br_stream(rb, rcons, &tr, NULL, &gtr, NULL);
            }
            struct k_sched_attr cur;
            memset(&cur, 0, sizeof(cur));
            cur.size = sizeof(cur);
            syscall(__NR_sched_getattr, 0, &cur, sizeof(cur), 0);
            if (cur.sched_util_min > seen_max_umin) seen_max_umin = cur.sched_util_min;
            int cpu = sched_getcpu();
            uint32_t rep_v[2] = { cur.sched_util_min, (uint32_t)cpu };
            binder_send_txn_or_reply(bfd, 1, 0, 0, 0, rep_v, sizeof(rep_v), NULL, 0, NULL, 0, NULL);
            binder_free_buf(bfd, tr.transaction_data.data_ptr);
        }
        /* Check restored uclamp_min after reply */
        struct k_sched_attr after;
        memset(&after, 0, sizeof(after));
        after.size = sizeof(after);
        syscall(__NR_sched_getattr, 0, &after, sizeof(after), 0);
        restored = (after.sched_util_min == 0);
out_srv:
        munmap(map, 128 * 1024); close(bfd);
        _exit((seen_max_umin >= 900 && restored) ? 0 : 5);
    }
    close(p_srv[1]);
    char c; read(p_srv[0], &c, 1); close(p_srv[0]);

    /* Boost client uclamp_min=900, uclamp_max=1024 */
    struct k_sched_attr csa;
    memset(&csa, 0, sizeof(csa));
    csa.size = sizeof(csa);
    csa.sched_flags = SCHED_FLAG_UTIL_CLAMP_MIN | SCHED_FLAG_UTIL_CLAMP_MAX;
    csa.sched_util_min = 900;
    csa.sched_util_max = 1024;
    syscall(__NR_sched_setattr, 0, &csa, 0);

    int bfd = open("/tmp/binderfs/pibinder", O_RDWR);
    void *map = mmap(NULL, 128 * 1024, PROT_READ, MAP_PRIVATE, bfd, 0);
    uint64_t rtts[200];
    uint32_t max_umin = 0, big_hits = 0;
    for (int i = 0; i < 200; i++) {
        uint8_t rb[512];
        int64_t rcons = 0;
        uint32_t req = (uint32_t)i;
        uint64_t t0 = mono_ns();
        binder_send_txn_or_reply(bfd, 0, 0, 10, 0, &req, 4, NULL, 0, rb, sizeof(rb), &rcons);
        struct binder_transaction_data_secctx rep;
        int gtr = 0;
        uint32_t br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
        while (br != BR_REPLY) {
            binder_tx_write(bfd, NULL, 0, rb, sizeof(rb), &rcons);
            br = parse_br_stream(rb, rcons, &rep, NULL, &gtr, NULL);
        }
        uint64_t t1 = mono_ns();
        rtts[i] = t1 - t0;
        if (rep.transaction_data.data_size >= 8) {
            const uint32_t *rv = (const uint32_t *)(uintptr_t)rep.transaction_data.data_ptr;
            if (rv[0] > max_umin) max_umin = rv[0];
            if (rv[1] >= 2) big_hits++;
        }
        binder_free_buf(bfd, rep.transaction_data.data_ptr);
    }
    munmap(map, 128 * 1024); close(bfd);
    /* Reset client uclamp before waiting */
    csa.sched_util_min = 0; csa.sched_util_max = 1024;
    syscall(__NR_sched_setattr, 0, &csa, 0);

    int st = 0;
    waitpid(srv, &st, 0);

    qsort(rtts, 200, sizeof(uint64_t), cmp_u64);
    uint64_t p50_us = rtts[100] / 1000ULL;
    uint64_t p99_us = rtts[198] / 1000ULL;

    char trbuf[65536];
    read_str("/sys/kernel/tracing/trace", trbuf, sizeof(trbuf));
    int has_trace = strstr(trbuf, "binder_transaction") != NULL;

    int pass = (WIFEXITED(st) && WEXITSTATUS(st) == 0 && max_umin >= 900 && big_hits > 0 && has_trace);
    char det[128];
    snprintf(det, sizeof(det), "umin=%u big_hits=%u/200 p50=%lluus p99=%lluus trace=%d",
             max_umin, big_hits, (unsigned long long)p50_us, (unsigned long long)p99_us, has_trace);
    emit("binder_pi_uclamp_inheritance", pass ? "PASS" : "FAIL", det);
}

/* Case 9: selinuxfs + mmap status + /proc/self/attr files + execve transition */
static void test_selinuxfs_and_proc_attr(void) {
    struct statfs sf;
    int sf_ok = (statfs("/sys/fs/selinux", &sf) == 0 && (unsigned long)sf.f_type == SELINUX_MAGIC);
    char lsm[256];
    read_str("/sys/kernel/security/lsm", lsm, sizeof(lsm));
    int lsm_ok = (strstr(lsm, "selinux") != NULL);

    int sfd = open("/sys/fs/selinux/status", O_RDONLY);
    void *bad_map = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, sfd, 0);
    int rw_blk = (bad_map == MAP_FAILED);
    if (bad_map != MAP_FAILED) munmap(bad_map, 4096);
    volatile struct selinux_status_t *sst = mmap(NULL, 4096, PROT_READ, MAP_SHARED, sfd, 0);
    int status_ok = 0;
    if (sst != MAP_FAILED) {
        uint32_t seq0 = sst->sequence;
        write_str("/sys/fs/selinux/enforce", "1");
        uint32_t seq1 = sst->sequence;
        uint32_t enf1 = sst->enforcing;
        write_str("/sys/fs/selinux/enforce", "0");
        uint32_t enf0 = sst->enforcing;
        status_ok = (sst->version == 1 && seq1 > seq0 && enf1 == 1 && enf0 == 0);
        munmap((void *)sst, 4096);
    }
    close(sfd);

    char cur[128];
    read_str("/proc/self/attr/current", cur, sizeof(cur));
    int cur_ok = (strcmp(cur, "u:r:kernel:s0") == 0);

    /* fscreate auto-labeling */
    write_str("/proc/self/attr/fscreate", "u:r:shell:s0");
    int ffd = open("/tmp/se_fscreate_test", O_CREAT | O_RDWR | O_TRUNC, 0644);
    char xval[128] = {0};
    long xr = syscall(__NR_fgetxattr, ffd, "security.selinux", xval, sizeof(xval));
    int fs_ok = (xr > 0 && strcmp(xval, "u:r:shell:s0") == 0);
    close(ffd);
    write_str("/proc/self/attr/fscreate", "");

    /* execve transition */
    pid_t ex = fork();
    if (ex == 0) {
        write_str("/proc/self/attr/exec", "u:r:shell:s0");
        char *argv[] = { "/bin/android_core_probe", "--check-exec-attr", NULL };
        char *envp[] = { NULL };
        execve("/bin/android_core_probe", argv, envp);
        _exit(99);
    }
    int st = 0;
    waitpid(ex, &st, 0);
    int ex_ok = (WIFEXITED(st) && WEXITSTATUS(st) == 0);

    int pass = (sf_ok && lsm_ok && rw_blk && status_ok && cur_ok && fs_ok && ex_ok);
    char det[128];
    snprintf(det, sizeof(det), "sf=%d lsm=%d st=%d cur=%d fs=%d ex=%d", sf_ok, lsm_ok, status_ok, cur_ok, fs_ok, ex_ok);
    emit("selinuxfs_and_proc_attr", pass ? "PASS" : "FAIL", det);
}

/* Case 10: SO_PEERSEC + SCM_SECURITY + Enforcing TE checks */
static void test_selinux_unix_peersec_and_enforcing_te(void) {
    /* SO_PEERSEC with ERANGE probe */
    write_str("/proc/self/attr/sockcreate", "u:r:shell:s0");
    int sv[2];
    socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
    write_str("/proc/self/attr/sockcreate", "");
    char pbuf[64] = {0};
    socklen_t plen = 4;
    int r_short = getsockopt(sv[0], SOL_SOCKET, SO_PEERSEC, pbuf, &plen);
    int e_short = errno;
    int peersec_erange = (r_short == -1 && e_short == ERANGE && plen == strlen("u:r:shell:s0") + 1);
    int r_full = getsockopt(sv[0], SOL_SOCKET, SO_PEERSEC, pbuf, &plen);
    int peersec_ok = (r_full == 0 && strcmp(pbuf, "u:r:shell:s0") == 0);
    close(sv[0]); close(sv[1]);

    /* SO_PASSSEC + SCM_SECURITY */
    int dv[2];
    socketpair(AF_UNIX, SOCK_DGRAM, 0, dv);
    int one = 1;
    setsockopt(dv[1], SOL_SOCKET, SO_PASSSEC, &one, sizeof(one));
    char b = 'Z';
    send(dv[0], &b, 1, 0);
    char cbuf[128];
    char rdb[4];
    struct iovec iov = { rdb, 1 };
    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov; msg.msg_iovlen = 1;
    msg.msg_control = cbuf; msg.msg_controllen = sizeof(cbuf);
    recvmsg(dv[1], &msg, 0);
    int scm_ok = 0;
    for (struct cmsghdr *cm = CMSG_FIRSTHDR(&msg); cm; cm = CMSG_NXTHDR(&msg, cm)) {
        if (cm->cmsg_level == SOL_SOCKET && cm->cmsg_type == SCM_SECURITY) {
            if (strcmp((const char *)CMSG_DATA(cm), "u:r:kernel:s0") == 0) scm_ok = 1;
        }
    }
    close(dv[0]); close(dv[1]);

    /* Load minimal TE policy and verify /sys/fs/selinux/access + enforcing mode */
    const char *pol = "allow dom_a dom_b:file read open\nallow dom_a binder_device:file read write open\nallow dom_a dom_b:binder call\nallow dom_a dom_b:unix_stream_socket connectto\n";
    int lfd = open("/sys/fs/selinux/load", O_WRONLY);
    int lw = (lfd >= 0 && write(lfd, pol, strlen(pol)) > 0);
    if (lfd >= 0) close(lfd);

    /* Switch enforcing ON so /sys/fs/selinux/access evaluates TE rules strictly */
    write_str("/sys/fs/selinux/enforce", "1");

    int afd = open("/sys/fs/selinux/access", O_RDWR);
    char qresp[128] = {0};
    int acc_ok = 0;
    if (afd >= 0) {
        const char *q = "u:r:dom_a:s0 u:r:dom_b:s0 6 43";
        write(afd, q, strlen(q));
        lseek(afd, 0, SEEK_SET);
        read(afd, qresp, sizeof(qresp) - 1);
        close(afd);
        /* allowed = 0x41 (READ|OPEN) */
        unsigned long long allowed = strtoull(qresp, NULL, 16);
        acc_ok = ((allowed & 0x43ULL) == 0x41ULL);
    }

    /* Label files + create listener in dom_c */
    int bf = open("/tmp/te_b_file", O_CREAT | O_RDWR | O_TRUNC, 0644);
    write(bf, "hi", 2);
    const char *blbl = "u:object_r:dom_b:s0";
    syscall(__NR_fsetxattr, bf, "security.selinux", blbl, strlen(blbl) + 1, 0);
    close(bf);

    /* Listener socket with dom_c sockcreate */
    unlink("/tmp/te_domc.sock");
    write_str("/proc/self/attr/sockcreate", "u:r:dom_c:s0");
    int lsock = socket(AF_UNIX, SOCK_STREAM, 0);
    write_str("/proc/self/attr/sockcreate", "");
    struct sockaddr_un un;
    memset(&un, 0, sizeof(un));
    un.sun_family = AF_UNIX;
    strcpy(un.sun_path, "/tmp/te_domc.sock");
    bind(lsock, (struct sockaddr *)&un, sizeof(un));
    listen(lsock, 4);

    /* Enforcing binder server in dom_c */
    int p_te[2];
    pipe(p_te);
    pid_t bsrv = fork();
    if (bsrv == 0) {
        close(p_te[0]);
        write_str("/proc/self/attr/current", "u:r:dom_c:s0");
        int sfd = open("/tmp/binderfs/testbinder", O_RDWR);
        void *map = mmap(NULL, 64 * 1024, PROT_READ, MAP_PRIVATE, sfd, 0);
        uint32_t z = 0;
        ioctl(sfd, BINDER_SET_CONTEXT_MGR, &z);
        write(p_te[1], "B", 1);
        close(p_te[1]);
        usleep(300000);
        munmap(map, 64 * 1024); close(sfd);
        _exit(0);
    }
    close(p_te[1]);
    char bc; read(p_te[0], &bc, 1); close(p_te[0]);

    pid_t ch = fork();
    if (ch == 0) {
        write_str("/proc/self/attr/current", "u:r:dom_a:s0");
        int rfd = open("/tmp/te_b_file", O_RDONLY);
        int read_allow = (rfd >= 0) ? 1 : 0;
        if (rfd >= 0) close(rfd);
        int wfd = open("/tmp/te_b_file", O_WRONLY);
        int write_deny = (wfd < 0 && errno == EACCES) ? 2 : 0;
        if (wfd >= 0) close(wfd);
        int csock = socket(AF_UNIX, SOCK_STREAM, 0);
        int rc = connect(csock, (struct sockaddr *)&un, sizeof(un));
        int conn_deny = (rc < 0 && errno == EACCES) ? 4 : 0;
        close(csock);

        /* Binder call from dom_a to dom_c -> BR_FAILED_REPLY */
        int cbfd = open("/tmp/binderfs/testbinder", O_RDWR);
        void *cmap = mmap(NULL, 64 * 1024, PROT_READ, MAP_PRIVATE, cbfd, 0);
        uint8_t rb[256];
        int64_t rcons = 0;
        uint32_t d = 1;
        binder_send_txn_or_reply(cbfd, 0, 0, 1, 0, &d, 4, NULL, 0, rb, sizeof(rb), &rcons);
        uint32_t br = parse_br_stream(rb, rcons, NULL, NULL, NULL, NULL);
        int binder_deny = (br == BR_FAILED_REPLY) ? 8 : 0;
        munmap(cmap, 64 * 1024); close(cbfd);

        _exit(read_allow | write_deny | conn_deny | binder_deny);
    }
    int st = 0;
    waitpid(ch, &st, 0);
    write_str("/sys/fs/selinux/enforce", "0");
    waitpid(bsrv, NULL, 0);
    close(lsock);

    int te_mask = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    int te_ok = (te_mask == 15);
    int pass = (peersec_erange && peersec_ok && scm_ok && lw && acc_ok && te_ok);
    char det[128];
    snprintf(det, sizeof(det), "peersec=%d/%d scm=%d lw=%d acc=%d(%s) te=%d(mask=%d)",
             peersec_erange, peersec_ok, scm_ok, lw, acc_ok, qresp, te_ok, te_mask);
    emit("selinux_unix_peersec_and_enforcing_te", pass ? "PASS" : "FAIL", det);
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--check-exec-attr") == 0) {
        char c[128], p[128];
        read_str("/proc/self/attr/current", c, sizeof(c));
        read_str("/proc/self/attr/prev", p, sizeof(p));
        return (strcmp(c, "u:r:shell:s0") == 0 && strcmp(p, "u:r:kernel:s0") == 0) ? 0 : 1;
    }

    test_pr_set_vma_anon_name();
    test_dma_heap_system_and_sync();
    test_ashmem_compat();
    test_binderfs_mount_and_ctl_add();
    test_binder_servicemanager_ipc_and_fds();
    test_binder_death_notification();
    test_binder_freeze_and_cgroup();
    test_binder_pi_uclamp_inheritance();
    test_selinuxfs_and_proc_attr();
    test_selinux_unix_peersec_and_enforcing_te();
    return 0;
}
