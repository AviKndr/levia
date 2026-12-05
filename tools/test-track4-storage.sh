#!/bin/bash
# Track 4/5/6 integrated storage, filesystem, VFS, mm, and net runtime probe.
# Uses a standalone initrd overlay + temporary MBR-partitioned disk under -snapshot
# (never modifies vm/init.sh or frozen disk images).
# Usage: [IMAGE=...] [TIMEOUT=180] test-track4-storage.sh
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM="${VM_DIR:-$KTREE/../vm}"
BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG="${IMAGE:-$BB/levia_kernel/image/Image}"
CC_MUSL="$KTREE/avos/tools/aarch64-linux-musl-gcc"
MKE2FS="${MKE2FS:-/opt/homebrew/opt/e2fsprogs/sbin/mke2fs}"
TIMEOUT_S="${TIMEOUT:-180}"
OUT="${OUT_DIR:-$(mktemp -d /tmp/avos_track4_storage.XXXXXX)}"
trap 'rm -rf "$OUT"' EXIT

if pgrep -a qemu >/dev/null 2>&1; then
  echo "test-track4-storage: ERROR: stray qemu process running:" >&2
  pgrep -a qemu >&2
  exit 1
fi

# Build MBR-partitioned raw image: 1 MiB header + 63 MiB ext4 partition 1 (LBA 2048, 129024 sectors).
"$MKE2FS" -q -t ext4 -b 4096 "$OUT/part1.ext4" 16128
python3 - "$OUT/mbr.bin" <<'PY'
import struct, sys
mbr = bytearray(1048576)
# Partition 1 at offset 446: status=0x00, type=0x83 (Linux), lba_start=2048, sectors=129024
mbr[446:462] = struct.pack("<B3sB3sII", 0x00, b"\x00\x01\x00", 0x83, b"\xfe\xff\xff", 2048, 129024)
mbr[510] = 0x55
mbr[511] = 0xAA
open(sys.argv[1], "wb").write(mbr)
PY
cat "$OUT/mbr.bin" "$OUT/part1.ext4" > "$OUT/partdisk.img"
rm -f "$OUT/mbr.bin" "$OUT/part1.ext4"

WORK="$OUT/initrd_root"
mkdir -p "$WORK"
if [ -f "$VM/initramfs.cpio" ]; then
  (cd "$WORK" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
elif [ -f "$VM/initramfs.cpio.gz" ]; then
  (cd "$WORK" && gzip -dc "$VM/initramfs.cpio.gz" | cpio -id --quiet 2>/dev/null || true)
else
  echo "test-track4-storage: ERROR: initramfs not found in $VM" >&2
  exit 1
fi

cat > "$OUT/track4_probe.c" <<'EOF'
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/if.h>
#include <linux/if_tun.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <time.h>
#include <unistd.h>

#ifndef FS_IOC_GETFLAGS
#define FS_IOC_GETFLAGS _IOR('f', 1, long)
#define FS_IOC_SETFLAGS _IOW('f', 2, long)
#endif
#ifndef FS_IMMUTABLE_FL
#define FS_IMMUTABLE_FL 0x00000010
#endif
#ifndef FALLOC_FL_KEEP_SIZE
#define FALLOC_FL_KEEP_SIZE 0x01
#endif
#ifndef FALLOC_FL_PUNCH_HOLE
#define FALLOC_FL_PUNCH_HOLE 0x02
#endif
#ifndef FALLOC_FL_ZERO_RANGE
#define FALLOC_FL_ZERO_RANGE 0x10
#endif
#ifndef STATX_BTIME
#define STATX_BTIME 0x00000800U
#endif
#ifndef STATX_DIOALIGN
#define STATX_DIOALIGN 0x00002000U
#endif
#ifndef MOUNT_ATTR_IDMAP
#define MOUNT_ATTR_IDMAP 0x00100000
#endif
#ifndef OPEN_TREE_CLONE
#define OPEN_TREE_CLONE 1
#endif
#ifndef MOVE_MOUNT_F_EMPTY_PATH
#define MOVE_MOUNT_F_EMPTY_PATH 0x00000004
#endif
#ifndef O_DIRECT
#define O_DIRECT 0200000
#endif

#define CHK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "T4_FAIL %s:%d: %s (errno=%d: %s)\n", \
                __FILE__, __LINE__, (msg), errno, strerror(errno)); \
        fflush(stderr); \
        exit(1); \
    } \
} while (0)

struct k_statx_ts { int64_t tv_sec; uint32_t tv_nsec; int32_t __rsvd; };
struct k_statx {
    uint32_t stx_mask;
    uint32_t stx_blksize;
    uint64_t stx_attributes;
    uint32_t stx_nlink;
    uint32_t stx_uid;
    uint32_t stx_gid;
    uint16_t stx_mode;
    uint16_t __spare0[1];
    uint64_t stx_ino;
    uint64_t stx_size;
    uint64_t stx_blocks;
    uint64_t stx_attributes_mask;
    struct k_statx_ts stx_atime;
    struct k_statx_ts stx_btime;
    struct k_statx_ts stx_ctime;
    struct k_statx_ts stx_mtime;
    uint32_t stx_rdev_major;
    uint32_t stx_rdev_minor;
    uint32_t stx_dev_major;
    uint32_t stx_dev_minor;
    uint64_t stx_mnt_id;
    uint32_t stx_dio_mem_align;
    uint32_t stx_dio_offset_align;
    uint8_t __pad[96];
};

struct k_mount_attr {
    uint64_t attr_set;
    uint64_t attr_clr;
    uint64_t propagation;
    uint64_t userns_fd;
};

static void read_file_str(const char *path, char *buf, size_t sz) {
    int fd = open(path, O_RDONLY);
    CHK(fd >= 0, path);
    ssize_t n = read(fd, buf, sz - 1);
    CHK(n >= 0, path);
    buf[n] = '\0';
    close(fd);
}

static void write_file_str(const char *path, const char *s) {
    int fd = open(path, O_WRONLY);
    CHK(fd >= 0, path);
    size_t len = strlen(s);
    CHK(write(fd, s, len) == (ssize_t)len, path);
    close(fd);
}

static void put_le16(uint8_t *p, uint16_t v) { p[0] = v & 0xff; p[1] = v >> 8; }
static void put_le32(uint8_t *p, uint32_t v) {
    p[0] = v & 0xff; p[1] = (v >> 8) & 0xff; p[2] = (v >> 16) & 0xff; p[3] = v >> 24;
}

static size_t build_acl5(uint8_t *out, uint16_t uo, uint32_t uid, uint16_t up,
                         uint16_t go, uint16_t mask, uint16_t other) {
    put_le32(out, 2); // POSIX_ACL_XATTR_VERSION
    uint8_t *e = out + 4;
    put_le16(e + 0, 1); put_le16(e + 2, uo); put_le32(e + 4, 0xffffffffU); e += 8;
    put_le16(e + 0, 2); put_le16(e + 2, up); put_le32(e + 4, uid); e += 8;
    put_le16(e + 0, 4); put_le16(e + 2, go); put_le32(e + 4, 0xffffffffU); e += 8;
    put_le16(e + 0, 16); put_le16(e + 2, mask); put_le32(e + 4, 0xffffffffU); e += 8;
    put_le16(e + 0, 32); put_le16(e + 2, other); put_le32(e + 4, 0xffffffffU);
    return 4 + 5 * 8;
}

int main(void) {
    char buf[4096];

    /* 1. Partition discovery + block ioctls + mount options */
    read_file_str("/proc/partitions", buf, sizeof(buf));
    CHK(strstr(buf, "vdb") && strstr(buf, "vdb1"), "/proc/partitions has vdb & vdb1");
    read_file_str("/sys/block/vdb/vdb1/partition", buf, sizeof(buf));
    CHK(atoi(buf) == 1, "sysfs vdb1 partition == 1");
    read_file_str("/sys/block/vdb/vdb1/start", buf, sizeof(buf));
    CHK(atoll(buf) == 2048, "sysfs vdb1 start == 2048");
    read_file_str("/sys/block/vdb/vdb1/size", buf, sizeof(buf));
    CHK(atoll(buf) == 129024, "sysfs vdb1 size == 129024");

    int bfd = open("/dev/vdb1", O_RDWR);
    CHK(bfd >= 0, "open /dev/vdb1");
    uint64_t bsz = 0;
    CHK(ioctl(bfd, 0x80081270UL /* BLKBSZGET */, &bsz) == 0 && bsz == 4096, "BLKBSZGET");
    CHK(ioctl(bfd, 0x1261 /* BLKFLSBUF */, 0) == 0, "BLKFLSBUF");
    close(bfd);

    CHK(mkdir("/mnt/p1", 0755) == 0 || errno == EEXIST, "mkdir /mnt/p1");
    CHK(mount("/dev/vdb1", "/mnt/p1", "ext4", 0, "data=ordered") == 0, "mount ext4 /dev/vdb1");
    printf("T4_PASS part_blk_mount\n");

    /* 2. Persistent ext4 xattrs across umount/remount */
    int fd = open("/mnt/p1/xfile", O_CREAT | O_RDWR | O_TRUNC, 0644);
    CHK(fd >= 0, "create xfile");
    close(fd);
    CHK(setxattr("/mnt/p1/xfile", "user.t4", "hello", 5, XATTR_CREATE) == 0, "xattr create");
    errno = 0;
    CHK(setxattr("/mnt/p1/xfile", "user.t4", "dup", 3, XATTR_CREATE) == -1 && errno == EEXIST, "xattr dup");
    CHK(setxattr("/mnt/p1/xfile", "user.t4", "world2", 6, XATTR_REPLACE) == 0, "xattr replace");
    CHK(umount("/mnt/p1") == 0, "umount /mnt/p1");
    CHK(mount("/dev/vdb1", "/mnt/p1", "ext4", 0, "data=ordered") == 0, "remount /mnt/p1");
    char xval[32] = {0};
    ssize_t xn = getxattr("/mnt/p1/xfile", "user.t4", xval, sizeof(xval));
    CHK(xn == 6 && memcmp(xval, "world2", 6) == 0, "xattr survived remount");
    char lbuf[256] = {0};
    ssize_t ln = listxattr("/mnt/p1/xfile", lbuf, sizeof(lbuf));
    CHK(ln >= 8, "listxattr");
    CHK(removexattr("/mnt/p1/xfile", "user.t4") == 0, "removexattr");
    errno = 0;
    CHK(getxattr("/mnt/p1/xfile", "user.t4", xval, sizeof(xval)) == -1 && errno == ENODATA, "removed ENODATA");
    printf("T4_PASS xattr_persist\n");

    /* 3. FS_IOC_GETFLAGS / FS_IOC_SETFLAGS */
    fd = open("/mnt/p1/imm", O_CREAT | O_RDWR | O_TRUNC, 0644);
    CHK(fd >= 0, "create imm");
    unsigned long fl = FS_IMMUTABLE_FL;
    CHK(ioctl(fd, FS_IOC_SETFLAGS, &fl) == 0, "set FS_IMMUTABLE_FL");
    fl = 0;
    CHK(ioctl(fd, FS_IOC_GETFLAGS, &fl) == 0 && (fl & FS_IMMUTABLE_FL), "get FS_IMMUTABLE_FL");
    close(fd);
    errno = 0;
    CHK(open("/mnt/p1/imm", O_WRONLY) == -1 && errno == EPERM, "immutable open O_WRONLY EPERM");
    errno = 0;
    CHK(unlink("/mnt/p1/imm") == -1 && errno == EPERM, "immutable unlink EPERM");
    fd = open("/mnt/p1/imm", O_RDONLY);
    CHK(fd >= 0, "open imm O_RDONLY");
    fl = 0;
    CHK(ioctl(fd, FS_IOC_SETFLAGS, &fl) == 0, "clear FS_IMMUTABLE_FL");
    close(fd);
    CHK(unlink("/mnt/p1/imm") == 0, "unlink cleared imm");
    printf("T4_PASS iflags\n");

    /* 4. Nanosecond stat/utimensat/statx + STATX_BTIME + STATX_DIOALIGN */
    fd = open("/mnt/p1/ts", O_CREAT | O_RDWR | O_TRUNC, 0644);
    CHK(fd >= 0, "create ts");
    close(fd);
    struct timespec ts[2] = { {1700000000, 123456789}, {1700000001, 987654321} };
    CHK(utimensat(AT_FDCWD, "/mnt/p1/ts", ts, 0) == 0, "utimensat nsec");
    struct stat st;
    CHK(stat("/mnt/p1/ts", &st) == 0, "stat ts");
    CHK(st.st_atim.tv_sec == 1700000000 && st.st_atim.tv_nsec == 123456789, "stat atime_nsec");
    CHK(st.st_mtim.tv_sec == 1700000001 && st.st_mtim.tv_nsec == 987654321, "stat mtime_nsec");
    struct k_statx sx;
    memset(&sx, 0, sizeof(sx));
    CHK(syscall(291, AT_FDCWD, "/mnt/p1/ts", 0, 0x0fffU | STATX_DIOALIGN, &sx) == 0, "statx");
    CHK((sx.stx_mask & STATX_BTIME) != 0, "STATX_BTIME");
    CHK((sx.stx_mask & STATX_DIOALIGN) != 0, "STATX_DIOALIGN");
    CHK(sx.stx_atime.tv_nsec == 123456789 && sx.stx_mtime.tv_nsec == 987654321, "statx nsec");
    CHK(sx.stx_dio_mem_align == 512 && sx.stx_dio_offset_align == 512, "statx dio align");
    printf("T4_PASS statx_nsec_dioalign\n");

    /* 5. POSIX ACLs + default inheritance */
    CHK(mkdir("/mnt/p1/acldir", 0755) == 0, "mkdir acldir");
    uint8_t acl_acc[64], acl_def[64];
    size_t acc_len = build_acl5(acl_acc, 7, 1000, 7, 5, 7, 0);
    size_t def_len = build_acl5(acl_def, 7, 1000, 6, 0, 6, 0);
    CHK(setxattr("/mnt/p1/acldir", "system.posix_acl_access", acl_acc, acc_len, 0) == 0, "set acl access");
    CHK(setxattr("/mnt/p1/acldir", "system.posix_acl_default", acl_def, def_len, 0) == 0, "set acl default");
    fd = open("/mnt/p1/acldir/inherited", O_CREAT | O_RDWR, 0660);
    CHK(fd >= 0, "create inherited acl file");
    close(fd);
    pid_t pid = fork();
    CHK(pid >= 0, "fork acl 1000");
    if (pid == 0) {
        CHK(setgid(1000) == 0 && setuid(1000) == 0, "setuid 1000");
        CHK(faccessat(AT_FDCWD, "/mnt/p1/acldir/inherited", R_OK | W_OK, 0) == 0, "faccessat acl allow");
        int afd = open("/mnt/p1/acldir/inherited", O_RDWR);
        CHK(afd >= 0, "open acl allow");
        close(afd);
        _exit(0);
    }
    int status = 0;
    CHK(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0, "acl 1000 child");
    pid = fork();
    CHK(pid >= 0, "fork acl 2000");
    if (pid == 0) {
        CHK(setgid(2000) == 0 && setuid(2000) == 0, "setuid 2000");
        errno = 0;
        int afd = open("/mnt/p1/acldir/inherited", O_RDONLY);
        CHK(afd == -1 && errno == EACCES, "open acl deny 2000");
        _exit(0);
    }
    CHK(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0, "acl 2000 child");
    printf("T4_PASS posix_acl\n");

    /* 6. fallocate, page cache mmap+read/write coherence, O_TRUNC, O_DIRECT, O_SYNC, syncfs */
    fd = open("/mnt/p1/coher", O_CREAT | O_RDWR | O_TRUNC, 0644);
    CHK(fd >= 0, "open coher");
    CHK(syscall(47 /* fallocate */, fd, 0, 0LL, 8192LL) == 0, "fallocate");
    uint8_t pat[8192];
    memset(pat, 'A', sizeof(pat));
    CHK(pwrite(fd, pat, sizeof(pat), 0) == sizeof(pat), "pwrite coher");
    CHK(syscall(47, fd, FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE, 4096LL, 4096LL) == 0, "punch_hole");
    CHK(syscall(47, fd, FALLOC_FL_ZERO_RANGE, 0LL, 1024LL) == 0, "zero_range");
    uint8_t rbuf[8192];
    CHK(pread(fd, rbuf, sizeof(rbuf), 0) == sizeof(rbuf), "pread after punch/zero");
    for (int i = 0; i < 1024; i++) CHK(rbuf[i] == 0, "zero_range bytes == 0");
    CHK(rbuf[1024] == 'A', "untouched byte == A");
    for (int i = 4096; i < 8192; i++) CHK(rbuf[i] == 0, "punch_hole bytes == 0");

    char *mp = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    CHK(mp != MAP_FAILED, "mmap shared coher");
    CHK(mp[1024] == 'A', "mmap sees write");
    memcpy(mp + 1024, "COHERENT", 8);
    CHK(msync(mp, 4096, MS_SYNC) == 0, "msync");
    CHK(munmap(mp, 4096) == 0, "munmap");
    char cbuf[16] = {0};
    CHK(pread(fd, cbuf, 8, 1024) == 8 && memcmp(cbuf, "COHERENT", 8) == 0, "pread sees mmap write");
    close(fd);

    /* O_TRUNC invalidates page cache */
    fd = open("/mnt/p1/coher", O_WRONLY | O_TRUNC);
    CHK(fd >= 0, "O_TRUNC");
    close(fd);
    fd = open("/mnt/p1/coher", O_RDONLY);
    CHK(fd >= 0 && read(fd, cbuf, 16) == 0, "read after O_TRUNC == 0");
    close(fd);

    /* O_DIRECT + O_SYNC + O_DSYNC + syncfs */
    void *abuf = NULL;
    CHK(posix_memalign(&abuf, 4096, 4096) == 0, "posix_memalign");
    memset(abuf, 'D', 4096);
    fd = open("/mnt/p1/direct", O_CREAT | O_RDWR | O_DIRECT, 0644);
    CHK(fd >= 0, "open O_DIRECT");
    CHK(pwrite(fd, abuf, 4096, 0) == 4096, "pwrite O_DIRECT");
    memset(abuf, 0, 4096);
    CHK(pread(fd, abuf, 4096, 0) == 4096 && ((char *)abuf)[0] == 'D', "pread O_DIRECT");
    close(fd);
    free(abuf);

    fd = open("/mnt/p1/osync", O_CREAT | O_WRONLY | O_SYNC, 0644);
    CHK(fd >= 0 && write(fd, "SYNC", 4) == 4 && syscall(267 /* syncfs */, fd) == 0, "O_SYNC + syncfs");
    close(fd);
    printf("T4_PASS falloc_cache_direct_sync\n");

    /* 7. open_tree + mount_setattr(MOUNT_ATTR_IDMAP) */
    CHK(mkdir("/mnt/p1/idsrc", 0755) == 0 && mkdir("/mnt/p1/iddst", 0755) == 0, "mkdir idmap");
    fd = open("/mnt/p1/idsrc/f", O_CREAT | O_RDWR, 0644);
    CHK(fd >= 0, "create idsrc/f");
    close(fd);
    int sync_p[2];
    CHK(pipe(sync_p) == 0, "pipe");
    pid_t upid = fork();
    CHK(upid >= 0, "fork userns");
    if (upid == 0) {
        close(sync_p[1]);
        CHK(unshare(CLONE_NEWUSER) == 0, "unshare CLONE_NEWUSER");
        char ch;
        (void)read(sync_p[0], &ch, 1);
        _exit(0);
    }
    close(sync_p[0]);
    usleep(50000);
    char ppath[128];
    snprintf(ppath, sizeof(ppath), "/proc/%d/setgroups", upid);
    write_file_str(ppath, "deny\n");
    snprintf(ppath, sizeof(ppath), "/proc/%d/uid_map", upid);
    write_file_str(ppath, "0 1000 100\n");
    snprintf(ppath, sizeof(ppath), "/proc/%d/gid_map", upid);
    write_file_str(ppath, "0 1000 100\n");
    snprintf(ppath, sizeof(ppath), "/proc/%d/ns/user", upid);
    int unsfd = open(ppath, O_RDONLY);
    CHK(unsfd >= 0, "open userns fd");
    int tfd = syscall(428 /* open_tree */, AT_FDCWD, "/mnt/p1/idsrc", OPEN_TREE_CLONE);
    CHK(tfd >= 0, "open_tree");
    struct k_mount_attr ma = { .attr_set = MOUNT_ATTR_IDMAP, .userns_fd = (uint64_t)unsfd };
    CHK(syscall(442 /* mount_setattr */, tfd, "", AT_EMPTY_PATH, &ma, sizeof(ma)) == 0, "mount_setattr IDMAP");
    CHK(syscall(429 /* move_mount */, tfd, "", AT_FDCWD, "/mnt/p1/iddst", MOVE_MOUNT_F_EMPTY_PATH) == 0, "move_mount idmap");
    close(tfd);
    close(unsfd);
    (void)write(sync_p[1], "x", 1);
    close(sync_p[1]);
    CHK(waitpid(upid, &status, 0) == upid, "wait userns");
    struct stat idst;
    CHK(stat("/mnt/p1/iddst/f", &idst) == 0 && idst.st_uid == 1000 && idst.st_gid == 1000, "idmap stat uid/gid == 1000");
    CHK(umount("/mnt/p1/iddst") == 0, "umount iddst");
    printf("T4_PASS idmap_mount\n");

    /* 8. Track 5 /proc & mm seams (meminfo/buddyinfo/smaps/oom_score/madvise/RLIMIT_AS) */
    read_file_str("/proc/meminfo", buf, sizeof(buf));
    CHK(strstr(buf, "MemTotal:") && strstr(buf, "Active:") && strstr(buf, "Dirty:"), "/proc/meminfo");
    read_file_str("/proc/vmstat", buf, sizeof(buf));
    CHK(strstr(buf, "nr_free_pages"), "/proc/vmstat");
    read_file_str("/proc/buddyinfo", buf, sizeof(buf));
    CHK(strstr(buf, "Node 0"), "/proc/buddyinfo");
    read_file_str("/proc/zoneinfo", buf, sizeof(buf));
    CHK(strstr(buf, "Node 0"), "/proc/zoneinfo");
    read_file_str("/proc/self/smaps", buf, sizeof(buf));
    CHK(strstr(buf, "VmFlags:") && strstr(buf, "Rss:"), "/proc/self/smaps");
    read_file_str("/proc/self/oom_score", buf, sizeof(buf));
    CHK(strlen(buf) > 0, "/proc/self/oom_score");

    void *mad = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHK(mad != MAP_FAILED, "mmap madvise");
    CHK(madvise(mad, 65536, 14 /* MADV_HUGEPAGE */) == 0, "MADV_HUGEPAGE");
    CHK(madvise(mad, 65536, 15 /* MADV_NOHUGEPAGE */) == 0, "MADV_NOHUGEPAGE");
    CHK(madvise(mad, 65536, 12 /* MADV_MERGEABLE */) == 0, "MADV_MERGEABLE");
    CHK(madvise(mad, 65536, 13 /* MADV_UNMERGEABLE */) == 0, "MADV_UNMERGEABLE");
    CHK(madvise(mad, 65536, 3 /* MADV_WILLNEED */) == 0, "MADV_WILLNEED");
    CHK(munmap(mad, 65536) == 0, "munmap madvise");

    pid = fork();
    CHK(pid >= 0, "fork RLIMIT_AS");
    if (pid == 0) {
        struct rlimit rl = { 4 * 1024 * 1024, 4 * 1024 * 1024 };
        CHK(setrlimit(RLIMIT_AS, &rl) == 0, "setrlimit RLIMIT_AS");
        errno = 0;
        void *rm = mmap((void *)0x30000000UL, 8 * 1024 * 1024, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
        CHK(rm == MAP_FAILED && errno == ENOMEM, "MAP_FIXED RLIMIT_AS ENOMEM");
        void *cb = sbrk(0);
        CHK(sbrk(8 * 1024 * 1024) == (void *)-1 && sbrk(0) == cb, "brk RLIMIT_AS clamped");
        _exit(0);
    }
    CHK(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0, "RLIMIT_AS child");
    printf("T5_PASS mm_proc_rlimit_madvise\n");

    /* 9. Track 6 /dev/net/tun & /proc/sys/net/ sysctls */
    int tfd_tun = open("/dev/net/tun", O_RDWR);
    CHK(tfd_tun >= 0, "open /dev/net/tun");
    struct ifreq ifr;
    memset(&ifr, 0, sizeof(ifr));
    strcpy(ifr.ifr_name, "t4tun0");
    ifr.ifr_flags = IFF_TUN | IFF_NO_PI;
    CHK(ioctl(tfd_tun, TUNSETIFF, &ifr) == 0, "TUNSETIFF");
    memset(&ifr, 0, sizeof(ifr));
    CHK(ioctl(tfd_tun, TUNGETIFF, &ifr) == 0 && strcmp(ifr.ifr_name, "t4tun0") == 0, "TUNGETIFF");
    close(tfd_tun);
    read_file_str("/proc/sys/net/core/somaxconn", buf, sizeof(buf));
    CHK(atoi(buf) > 0, "somaxconn");
    read_file_str("/proc/sys/net/ipv4/tcp_congestion_control", buf, sizeof(buf));
    CHK(strlen(buf) > 0, "tcp_congestion_control");
    write_file_str("/proc/sys/net/ipv4/route/flush", "1\n");
    printf("T6_PASS tun_net_sysctls\n");

    /* Cleanup + BLKDISCARD check after umount */
    CHK(umount("/mnt/p1") == 0, "final umount");
    bfd = open("/dev/vdb1", O_RDWR);
    CHK(bfd >= 0, "open /dev/vdb1 for discard");
    uint64_t range[2] = { 0, 4096 };
    CHK(ioctl(bfd, 0x1277 /* BLKDISCARD */, range) == 0, "BLKDISCARD");
    close(bfd);

    printf("TRACK4_STORAGE_PASS\n");
    return 0;
}
EOF

"$CC_MUSL" -O2 -static -o "$WORK/bin/track4_probe" "$OUT/track4_probe.c"

cat > "$WORK/t4.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mount -t tmpfs tmpfs /tmp
/bin/track4_probe
rc=$?
echo "TRACK4_EXIT rc=$rc"
dmesg | grep -E "PANIC|Oops:|BUG:|WARNING:|Unable to handle" || echo "TRACK4_DMESG_CLEAN"
sync
poweroff -f
EOF
chmod +x "$WORK/t4.sh"
(cd "$WORK" && find . | cpio -o -H newc --quiet | gzip -9) > "$OUT/t4.cpio.gz"

LOGF="$OUT/track4_storage.log"
rc=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M virt,accel=hvf -cpu host -smp 4 -m 2048 \
  -kernel "$IMG" -initrd "$OUT/t4.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/t4.sh panic=-1 loglevel=7" \
  -drive "file=$VM/disk.ext4,format=raw,if=none,id=d0" -device virtio-blk-pci,drive=d0 \
  -drive "file=$OUT/partdisk.img,format=raw,if=none,id=d1" -device virtio-blk-pci,drive=d1 \
  -netdev user,id=n0 -device virtio-net-pci,netdev=n0 \
  -nographic -no-reboot -snapshot </dev/null > "$LOGF" 2>&1 || rc=$?

tr -d '\r' < "$LOGF" | grep -E "T4_PASS|T5_PASS|T6_PASS|TRACK4_|T4_FAIL" || true
if [ "$rc" -ne 0 ] || ! grep -q "TRACK4_STORAGE_PASS" "$LOGF" || grep -qE "PANIC|Oops:|BUG:|T4_FAIL" "$LOGF"; then
  echo "FAIL - test-track4-storage failed (rc=$rc):" >&2
  tail -n 60 "$LOGF" >&2
  exit 1
fi
echo "TEST_TRACK4_STORAGE_CLEAN"
