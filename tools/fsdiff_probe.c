#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/falloc.h>
#include <linux/fs.h>
#include <linux/openat2.h>
#include <linux/stat.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <unistd.h>

#ifndef __NR_openat2
#define __NR_openat2 437
#endif
#ifndef __NR_statx
#define __NR_statx 291
#endif
#ifndef __NR_renameat2
#define __NR_renameat2 276
#endif
#ifndef __NR_copy_file_range
#define __NR_copy_file_range 285
#endif
#ifndef RENAME_NOREPLACE
#define RENAME_NOREPLACE (1 << 0)
#endif
#ifndef RENAME_EXCHANGE
#define RENAME_EXCHANGE (1 << 1)
#endif

static void emit(const char *fstype, const char *name, const char *status, int rc, int err, const char *detail) {
    printf("FSDIFF_CASE %s:%s %s rc=%d errno=%d detail=%s\n",
           fstype, name, status, rc, err, detail ? detail : "-");
    fflush(stdout);
}

static int sys_openat2(int dfd, const char *path, struct open_how *how, size_t size) {
    return (int)syscall(__NR_openat2, dfd, path, how, size);
}

static int sys_renameat2(int olddfd, const char *oldp, int newdfd, const char *newp, unsigned flags) {
    return (int)syscall(__NR_renameat2, olddfd, oldp, newdfd, newp, flags);
}

static int sys_statx(int dfd, const char *path, int flags, unsigned mask, struct statx *stx) {
    return (int)syscall(__NR_statx, dfd, path, flags, mask, stx);
}

static ssize_t sys_copy_file_range(int fd_in, off_t *off_in, int fd_out, off_t *off_out, size_t len, unsigned flags) {
    return (ssize_t)syscall(__NR_copy_file_range, fd_in, off_in, fd_out, off_out, len, flags);
}

static void test_open_flags(const char *fstype, int dfd) {
    int fd = openat(dfd, "o_test", O_CREAT | O_EXCL | O_RDWR, 0644);
    if (fd < 0) { emit(fstype, "open_creat_excl_trunc_append", "FAIL", -1, errno, "create"); return; }
    write(fd, "hello", 5);
    close(fd);

    errno = 0;
    int fd_excl = openat(dfd, "o_test", O_CREAT | O_EXCL | O_RDWR, 0644);
    int e_excl = errno;

    int fd_tr = openat(dfd, "o_test", O_RDWR | O_TRUNC);
    struct stat st = {0};
    fstat(fd_tr, &st);
    write(fd_tr, "abc", 3);
    close(fd_tr);

    int fd_ap = openat(dfd, "o_test", O_RDWR | O_APPEND);
    lseek(fd_ap, 0, SEEK_SET);
    write(fd_ap, "xyz", 3);
    char buf[16] = {0};
    pread(fd_ap, buf, 16, 0);
    close(fd_ap);
    unlinkat(dfd, "o_test", 0);

    int ok = (fd_excl == -1 && e_excl == EEXIST && st.st_size == 0 && memcmp(buf, "abcxyz", 6) == 0);
    char det[64];
    snprintf(det, sizeof(det), "excl=%d/%d,trunc_sz=%lld,buf=%.6s", fd_excl, e_excl, (long long)st.st_size, buf);
    emit(fstype, "open_creat_excl_trunc_append", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);

    /* O_DIRECTORY, O_NOFOLLOW, O_CLOEXEC */
    int fd_reg = openat(dfd, "regf", O_CREAT | O_RDWR | O_CLOEXEC, 0644);
    int clo = (fd_reg >= 0) ? fcntl(fd_reg, F_GETFD) : -1;
    if (fd_reg >= 0) close(fd_reg);
    errno = 0;
    int fd_dir = openat(dfd, "regf", O_RDONLY | O_DIRECTORY);
    int e_dir = errno;
    if (fd_dir >= 0) close(fd_dir);
    symlinkat("regf", dfd, "reglink");
    errno = 0;
    int fd_nf = openat(dfd, "reglink", O_RDONLY | O_NOFOLLOW);
    int e_nf = errno;
    if (fd_nf >= 0) close(fd_nf);
    unlinkat(dfd, "reglink", 0);
    unlinkat(dfd, "regf", 0);
    int ok2 = ((clo & FD_CLOEXEC) != 0 && fd_dir == -1 && e_dir == ENOTDIR && fd_nf == -1 && e_nf == ELOOP);
    snprintf(det, sizeof(det), "clo=%d,dir=%d/%d,nf=%d/%d", clo, fd_dir, e_dir, fd_nf, e_nf);
    emit(fstype, "open_dir_nofollow_cloexec", ok2 ? "PASS" : "FAIL", ok2 ? 0 : -1, 0, det);
}

static void test_openat2(const char *fstype, int dfd) {
    mkdirat(dfd, "sub", 0755);
    int sub = openat(dfd, "sub", O_RDONLY | O_DIRECTORY);
    int f = openat(sub, "in.txt", O_CREAT | O_RDWR, 0644);
    if (f >= 0) { write(f, "ok", 2); close(f); }
    symlinkat("in.txt", sub, "sym");

    struct open_how how = {.flags = O_RDONLY, .resolve = RESOLVE_BENEATH};
    errno = 0;
    int r_esc = sys_openat2(sub, "../sub/in.txt", &how, sizeof(how));
    int e_esc = errno;
    if (r_esc >= 0) close(r_esc);

    struct open_how how_ns = {.flags = O_RDONLY, .resolve = RESOLVE_NO_SYMLINKS};
    errno = 0;
    int r_sym = sys_openat2(sub, "sym", &how_ns, sizeof(how_ns));
    int e_sym = errno;
    if (r_sym >= 0) close(r_sym);

    struct open_how how_ok = {.flags = O_RDONLY, .resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS};
    int r_ok = sys_openat2(sub, "in.txt", &how_ok, sizeof(how_ok));
    if (r_ok >= 0) close(r_ok);

    unlinkat(sub, "sym", 0);
    unlinkat(sub, "in.txt", 0);
    close(sub);
    unlinkat(dfd, "sub", AT_REMOVEDIR);

    int ok = (r_esc == -1 && e_esc == EXDEV && r_sym == -1 && e_sym == ELOOP && r_ok >= 0);
    char det[64];
    snprintf(det, sizeof(det), "esc=%d/%d,sym=%d/%d,ok=%d", r_esc, e_esc, r_sym, e_sym, r_ok >= 0);
    emit(fstype, "openat2_resolve", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
}

static void test_pread_pwrite_vectored(const char *fstype, int dfd) {
    int fd = openat(dfd, "pio.bin", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd < 0) { emit(fstype, "pread_pwrite_vectored", "FAIL", -1, errno, "open"); return; }
    write(fd, "0123456789", 10);
    lseek(fd, 2, SEEK_SET);
    pwrite(fd, "XY", 2, 5);
    off_t cur = lseek(fd, 0, SEEK_CUR);
    char rb[4] = {0};
    pread(fd, rb, 2, 5);
    off_t cur2 = lseek(fd, 0, SEEK_CUR);

    char a[] = "AA", b[] = "BBB";
    struct iovec wiov[2] = {{a, 2}, {b, 3}};
    pwritev(fd, wiov, 2, 10);
    char ra[3] = {0}, rbc[4] = {0};
    struct iovec riov[2] = {{ra, 2}, {rbc, 3}};
    preadv(fd, riov, 2, 10);
    close(fd);
    unlinkat(dfd, "pio.bin", 0);

    int ok = (cur == 2 && cur2 == 2 && memcmp(rb, "XY", 2) == 0 &&
              memcmp(ra, "AA", 2) == 0 && memcmp(rbc, "BBB", 3) == 0);
    emit(fstype, "pread_pwrite_vectored", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "mismatch");
}

static void test_lseek_sparse_truncate(const char *fstype, int dfd) {
    int fd = openat(dfd, "sparse.bin", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd < 0) { emit(fstype, "lseek_sparse_truncate", "FAIL", -1, errno, "open"); return; }
    pwrite(fd, "END", 3, 65536);
    struct stat st1 = {0};
    fstat(fd, &st1);
    char z[16] = {0}, got[16] = {0};
    pread(fd, got, 16, 4096);
    off_t d_off = lseek(fd, 0, SEEK_DATA);
    off_t h_off = lseek(fd, 0, SEEK_HOLE);
    ftruncate(fd, 8192);
    ftruncate(fd, 16384);
    struct stat st2 = {0};
    fstat(fd, &st2);
    char tail[8] = {0};
    pread(fd, tail, 8, 12000);
    close(fd);
    unlinkat(dfd, "sparse.bin", 0);

    int ok = (st1.st_size == 65539 && memcmp(got, z, 16) == 0 &&
              d_off >= 0 && h_off >= 0 && st2.st_size == 16384 && memcmp(tail, z, 8) == 0);
    char det[96];
    snprintf(det, sizeof(det), "sz1=%lld,d=%lld,h=%lld,sz2=%lld",
             (long long)st1.st_size, (long long)d_off, (long long)h_off, (long long)st2.st_size);
    emit(fstype, "lseek_sparse_truncate", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
}

static void test_fallocate(const char *fstype, int dfd) {
    int fd = openat(dfd, "falloc.bin", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd < 0) { emit(fstype, "fallocate_ops", "FAIL", -1, errno, "open"); return; }
    int r1 = fallocate(fd, 0, 0, 16384);
    struct stat st1 = {0}; fstat(fd, &st1);
    uint8_t pat[4096];
    memset(pat, 0xAB, sizeof(pat));
    pwrite(fd, pat, sizeof(pat), 4096);
    int r2 = fallocate(fd, FALLOC_FL_KEEP_SIZE, 16384, 8192);
    struct stat st2 = {0}; fstat(fd, &st2);
    int r3 = fallocate(fd, FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE, 4096, 4096);
    uint8_t check[16] = {1};
    pread(fd, check, sizeof(check), 4096);
    uint8_t zeros[16] = {0};
    errno = 0;
    int r4 = fallocate(fd, FALLOC_FL_ZERO_RANGE, 0, 4096);
    int e4 = errno;
    close(fd);
    unlinkat(dfd, "falloc.bin", 0);
    int zero_ok = (strcmp(fstype, "ext4") == 0) ? (r4 == 0) : (r4 == 0 || (r4 == -1 && e4 == EOPNOTSUPP));
    int ok = (r1 == 0 && st1.st_size == 16384 && r2 == 0 && st2.st_size == 16384 &&
              r3 == 0 && memcmp(check, zeros, 16) == 0 && zero_ok);
    char det[64];
    snprintf(det, sizeof(det), "r=%d/%d/%d/%d(%d),sz=%lld/%lld", r1, r2, r3, r4, e4, (long long)st1.st_size, (long long)st2.st_size);
    emit(fstype, "fallocate_ops", ok ? "PASS" : "FAIL", ok ? 0 : -1, ok ? 0 : e4, det);
}

static void test_copy_file_range_and_mmap(const char *fstype, int dfd) {
    int sfd = openat(dfd, "cfr_src", O_CREAT | O_RDWR | O_TRUNC, 0644);
    int df = openat(dfd, "cfr_dst", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (sfd < 0 || df < 0) {
        if (sfd >= 0) close(sfd);
        if (df >= 0) close(df);
        emit(fstype, "copy_file_range", "FAIL", -1, errno, "open");
        return;
    }
    uint8_t src[16384];
    for (size_t i = 0; i < sizeof(src); i++) src[i] = (uint8_t)((i * 29 + 5) & 0xff);
    write(sfd, src, sizeof(src));
    off_t in_off = 4096, out_off = 0;
    ssize_t cp = sys_copy_file_range(sfd, &in_off, df, &out_off, 8192, 0);
    uint8_t dst[8192] = {0};
    pread(df, dst, sizeof(dst), 0);
    int cfr_ok = (cp == 8192 && in_off == 12288 && out_off == 8192 && memcmp(src + 4096, dst, 8192) == 0);
    close(df);
    unlinkat(dfd, "cfr_dst", 0);

    /* MAP_SHARED writeback */
    void *m = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, sfd, 0);
    int mm_ok = 0;
    if (m != MAP_FAILED) {
        memcpy(m, "MMAP_WB!", 8);
        msync(m, 4096, MS_SYNC);
        munmap(m, 4096);
        fsync(sfd);
        char rb[8] = {0};
        pread(sfd, rb, 8, 0);
        mm_ok = (memcmp(rb, "MMAP_WB!", 8) == 0);
    }
    close(sfd);
    unlinkat(dfd, "cfr_src", 0);

    emit(fstype, "copy_file_range", cfr_ok ? "PASS" : "FAIL", cfr_ok ? 0 : -1, cfr_ok ? 0 : errno, cfr_ok ? "ok" : "mismatch");
    emit(fstype, "mmap_shared_writeback", mm_ok ? "PASS" : "FAIL", mm_ok ? 0 : -1, mm_ok ? 0 : errno, mm_ok ? "ok" : "mismatch");
}

static void test_links_rename_dir_statx_xattr(const char *fstype, int dfd) {
    /* Hard link & unlinked open survival */
    int fd = openat(dfd, "hl_a", O_CREAT | O_RDWR | O_TRUNC, 0644);
    write(fd, "survive", 7);
    linkat(dfd, "hl_a", dfd, "hl_b", 0);
    struct stat st1 = {0}, st2 = {0};
    statat: ;
    fstatat(dfd, "hl_b", &st1, 0);
    unlinkat(dfd, "hl_a", 0);
    unlinkat(dfd, "hl_b", 0);
    fstat(fd, &st2);
    char rb[16] = {0};
    pread(fd, rb, 7, 0);
    close(fd);
    int hl_ok = (st1.st_nlink == 2 && st2.st_nlink == 0 && memcmp(rb, "survive", 7) == 0);
    (void)&&statat;
    emit(fstype, "hardlink_unlinked_open", hl_ok ? "PASS" : "FAIL", hl_ok ? 0 : -1, 0, hl_ok ? "ok" : "nlink_mismatch");

    /* Symlink + ELOOP */
    symlinkat("sym2", dfd, "sym1");
    symlinkat("sym1", dfd, "sym2");
    char lbuf[32] = {0};
    ssize_t rl = readlinkat(dfd, "sym1", lbuf, sizeof(lbuf));
    errno = 0;
    int el = openat(dfd, "sym1", O_RDONLY);
    int e_el = errno;
    if (el >= 0) close(el);
    unlinkat(dfd, "sym1", 0);
    unlinkat(dfd, "sym2", 0);
    int sym_ok = (rl == 4 && memcmp(lbuf, "sym2", 4) == 0 && el == -1 && e_el == ELOOP);
    emit(fstype, "symlink_and_eloop", sym_ok ? "PASS" : "FAIL", sym_ok ? 0 : -1, 0, sym_ok ? "ok" : "fail");

    /* renameat2: normal, RENAME_NOREPLACE, RENAME_EXCHANGE */
    int f1 = openat(dfd, "rn1", O_CREAT | O_RDWR, 0644); write(f1, "ONE", 3); close(f1);
    int f2 = openat(dfd, "rn2", O_CREAT | O_RDWR, 0644); write(f2, "TWO", 3); close(f2);
    errno = 0;
    int r_nr = sys_renameat2(dfd, "rn1", dfd, "rn2", RENAME_NOREPLACE);
    int e_nr = errno;
    int r_ex = sys_renameat2(dfd, "rn1", dfd, "rn2", RENAME_EXCHANGE);
    char b1[8] = {0}, b2[8] = {0};
    f1 = openat(dfd, "rn1", O_RDONLY); if (f1 >= 0) { read(f1, b1, 3); close(f1); }
    f2 = openat(dfd, "rn2", O_RDONLY); if (f2 >= 0) { read(f2, b2, 3); close(f2); }
    int r_mv = sys_renameat2(dfd, "rn1", dfd, "rn3", 0);
    unlinkat(dfd, "rn2", 0);
    unlinkat(dfd, "rn3", 0);
    int rn_ok = (r_nr == -1 && e_nr == EEXIST && r_ex == 0 &&
                 memcmp(b1, "TWO", 3) == 0 && memcmp(b2, "ONE", 3) == 0 && r_mv == 0);
    char det[64];
    snprintf(det, sizeof(det), "nr=%d/%d,ex=%d,b1=%.3s,b2=%.3s,mv=%d", r_nr, e_nr, r_ex, b1, b2, r_mv);
    emit(fstype, "renameat2_flags", rn_ok ? "PASS" : "FAIL", rn_ok ? 0 : -1, 0, det);

    /* mkdir / rmdir ENOTEMPTY + large dir (256 files) */
    mkdirat(dfd, "bigdir", 0755);
    int bd = openat(dfd, "bigdir", O_RDONLY | O_DIRECTORY);
    for (int i = 0; i < 256; i++) {
        char fn[32];
        snprintf(fn, sizeof(fn), "file_%03d", i);
        int cf = openat(bd, fn, O_CREAT | O_WRONLY, 0644);
        if (cf >= 0) close(cf);
    }
    errno = 0;
    int rm_ne = unlinkat(dfd, "bigdir", AT_REMOVEDIR);
    int e_ne = errno;
    DIR *dp = fdopendir(dup(bd));
    int seen = 0;
    struct dirent *de;
    while (dp && (de = readdir(dp)) != NULL) {
        if (strncmp(de->d_name, "file_", 5) == 0) seen++;
    }
    if (dp) closedir(dp);
    for (int i = 0; i < 256; i++) {
        char fn[32];
        snprintf(fn, sizeof(fn), "file_%03d", i);
        unlinkat(bd, fn, 0);
    }
    close(bd);
    int rm_ok = unlinkat(dfd, "bigdir", AT_REMOVEDIR);
    int dir_ok = (rm_ne == -1 && e_ne == ENOTEMPTY && seen == 256 && rm_ok == 0);
    snprintf(det, sizeof(det), "ne=%d/%d,seen=%d,rm=%d", rm_ne, e_ne, seen, rm_ok);
    emit(fstype, "large_dir_and_rmdir", dir_ok ? "PASS" : "FAIL", dir_ok ? 0 : -1, 0, det);

    /* statx, chmod, utimensat, xattr */
    int xf = openat(dfd, "xfile", O_CREAT | O_RDWR, 0644);
    fchmod(xf, 0640);
    struct timespec ts[2] = {{1700000000, 123000}, {1700000100, 456000}};
    futimens(xf, ts);
    struct statx stx = {0};
    int sx = sys_statx(xf, "", AT_EMPTY_PATH, STATX_BASIC_STATS, &stx);
    int xa1 = fsetxattr(xf, "user.levia", "v1", 2, 0);
    char xval[16] = {0};
    ssize_t xg = fgetxattr(xf, "user.levia", xval, sizeof(xval));
    char xlist[128] = {0};
    ssize_t xl = flistxattr(xf, xlist, sizeof(xlist));
    int xr = fremovexattr(xf, "user.levia");
    errno = 0;
    ssize_t xg2 = fgetxattr(xf, "user.levia", xval, sizeof(xval));
    int e_xg2 = errno;
    close(xf);
    unlinkat(dfd, "xfile", 0);

    int meta_ok = (sx == 0 && (stx.stx_mode & 0777) == 0640 && stx.stx_mtime.tv_sec == 1700000100);
    emit(fstype, "statx_chmod_utimens", meta_ok ? "PASS" : "FAIL", meta_ok ? 0 : -1, 0, meta_ok ? "ok" : "meta_mismatch");

    int xa_ok = (xa1 == 0 && xg == 2 && memcmp(xval, "v1", 2) == 0 && xl > 0 && xr == 0 && xg2 == -1 && e_xg2 == ENODATA);
    snprintf(det, sizeof(det), "set=%d,get=%zd,list=%zd,rm=%d,after=%zd/%d", xa1, xg, xl, xr, xg2, e_xg2);
    emit(fstype, "xattr_user", xa_ok ? "PASS" : "FAIL", xa_ok ? 0 : -1, 0, det);
}

static void test_locks(const char *fstype, int dfd) {
    int fd = openat(dfd, "lockf", O_CREAT | O_RDWR | O_TRUNC, 0644);
    write(fd, "0123456789abcdef", 16);
    flock(fd, LOCK_EX);
    pid_t p1 = fork();
    if (p1 == 0) {
        int cfd = openat(dfd, "lockf", O_RDWR);
        int r = flock(cfd, LOCK_EX | LOCK_NB);
        int e = errno;
        close(cfd);
        _exit((r == -1 && e == EWOULDBLOCK) ? 0 : 1);
    }
    int st1 = 0; waitpid(p1, &st1, 0);
    flock(fd, LOCK_UN);

    struct flock fl = {.l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 4, .l_len = 8};
    int s1 = fcntl(fd, F_SETLK, &fl);
    pid_t p2 = fork();
    if (p2 == 0) {
        int cfd = openat(dfd, "lockf", O_RDWR);
        struct flock probe = {.l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = 6, .l_len = 4};
        int g = fcntl(cfd, F_GETLK, &probe);
        close(cfd);
        _exit((g == 0 && probe.l_type == F_WRLCK && probe.l_start == 4 && probe.l_len == 8) ? 0 : 1);
    }
    int st2 = 0; waitpid(p2, &st2, 0);
    fl.l_type = F_UNLCK;
    fcntl(fd, F_SETLK, &fl);
    close(fd);
    unlinkat(dfd, "lockf", 0);

    int ok = (WIFEXITED(st1) && WEXITSTATUS(st1) == 0 && s1 == 0 && WIFEXITED(st2) && WEXITSTATUS(st2) == 0);
    emit(fstype, "flock_and_fcntl_lock", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, ok ? "ok" : "lock_fail");
}

static void test_overlay_specific(int dfd, const char *lower_dir) {
    /* lower_dir already contains lower.txt="LOWDATA" and rm_me.txt="GONE" */
    int fd = openat(dfd, "lower.txt", O_RDWR | O_APPEND);
    if (fd >= 0) { write(fd, "+UP", 3); close(fd); }
    char m_buf[32] = {0}, l_buf[32] = {0};
    fd = openat(dfd, "lower.txt", O_RDONLY);
    if (fd >= 0) { read(fd, m_buf, sizeof(m_buf)); close(fd); }

    char lpath[256];
    snprintf(lpath, sizeof(lpath), "%s/lower.txt", lower_dir);
    int lfd = open(lpath, O_RDONLY);
    if (lfd >= 0) { read(lfd, l_buf, sizeof(l_buf)); close(lfd); }

    int ur = unlinkat(dfd, "rm_me.txt", 0);
    errno = 0;
    int af = openat(dfd, "rm_me.txt", O_RDONLY);
    int e_af = errno;
    if (af >= 0) close(af);

    int ok = (strcmp(m_buf, "LOWDATA+UP") == 0 && strcmp(l_buf, "LOWDATA") == 0 &&
              ur == 0 && af == -1 && e_af == ENOENT);
    char det[96];
    snprintf(det, sizeof(det), "m=%s,l=%s,ur=%d,af=%d/%d", m_buf, l_buf, ur, af, e_af);
    emit("overlayfs", "copyup_and_whiteout", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
}

static int write_cross(const char *root) {
    int dfd = open(root, O_RDONLY | O_DIRECTORY);
    if (dfd < 0) return 1;
    int fd = openat(dfd, "cross_256k.bin", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd < 0) return 1;
    uint8_t buf[4096];
    for (int p = 0; p < 64; p++) {
        for (int i = 0; i < 4096; i++) buf[i] = (uint8_t)((p * 37 + i * 13 + 7) & 0xff);
        if (write(fd, buf, sizeof(buf)) != sizeof(buf)) return 1;
    }
    fsetxattr(fd, "user.levia", "cross-ok", 8, 0);
    fsync(fd);
    close(fd);

    symlinkat("cross_256k.bin", dfd, "cross_link");
    linkat(dfd, "cross_256k.bin", dfd, "cross_hard", 0);
    mkdirat(dfd, "cross_dir", 0755);
    int sub = openat(dfd, "cross_dir", O_RDONLY | O_DIRECTORY);
    for (int i = 0; i < 120; i++) {
        char fn[32], body[32];
        snprintf(fn, sizeof(fn), "f_%03d", i);
        int bl = snprintf(body, sizeof(body), "item-%03d\n", i);
        int cf = openat(sub, fn, O_CREAT | O_RDWR | O_TRUNC, 0644);
        write(cf, body, (size_t)bl);
        fsync(cf);
        close(cf);
    }
    fsync(sub);
    close(sub);
    fsync(dfd);
    close(dfd);
    emit("ext4_cross", "write_cross", "PASS", 0, 0, "ok");
    return 0;
}

static int verify_cross(const char *root) {
    int dfd = open(root, O_RDONLY | O_DIRECTORY);
    if (dfd < 0) { emit("ext4_cross", "verify_cross", "FAIL", -1, errno, "opendir"); return 1; }
    int fd = openat(dfd, "cross_256k.bin", O_RDONLY);
    if (fd < 0) { emit("ext4_cross", "verify_cross", "FAIL", -1, errno, "open_bin"); return 1; }
    uint8_t buf[4096];
    int data_ok = 1;
    for (int p = 0; p < 64 && data_ok; p++) {
        if (read(fd, buf, sizeof(buf)) != sizeof(buf)) { data_ok = 0; break; }
        for (int i = 0; i < 4096; i++) {
            if (buf[i] != (uint8_t)((p * 37 + i * 13 + 7) & 0xff)) { data_ok = 0; break; }
        }
    }
    char xval[16] = {0};
    ssize_t xg = fgetxattr(fd, "user.levia", xval, sizeof(xval));
    struct stat st_orig = {0}, st_hard = {0};
    fstat(fd, &st_orig);
    close(fd);

    fstatat(dfd, "cross_hard", &st_hard, 0);
    char lbuf[64] = {0};
    ssize_t rl = readlinkat(dfd, "cross_link", lbuf, sizeof(lbuf));

    int sub = openat(dfd, "cross_dir", O_RDONLY | O_DIRECTORY);
    int dir_ok = (sub >= 0);
    for (int i = 0; i < 120 && dir_ok; i++) {
        char fn[32], want[32], got[32] = {0};
        snprintf(fn, sizeof(fn), "f_%03d", i);
        int wl = snprintf(want, sizeof(want), "item-%03d\n", i);
        int cf = openat(sub, fn, O_RDONLY);
        if (cf < 0 || read(cf, got, sizeof(got)) != wl || memcmp(got, want, (size_t)wl) != 0) dir_ok = 0;
        if (cf >= 0) close(cf);
    }
    if (sub >= 0) close(sub);
    close(dfd);

    int ok = (data_ok && xg == 8 && memcmp(xval, "cross-ok", 8) == 0 &&
              st_orig.st_ino == st_hard.st_ino && st_orig.st_nlink >= 2 &&
              rl == 14 && memcmp(lbuf, "cross_256k.bin", 14) == 0 && dir_ok);
    char det[96];
    snprintf(det, sizeof(det), "data=%d,xg=%zd,ino=%d,nlink=%lu,rl=%zd,dir=%d",
             data_ok, xg, st_orig.st_ino == st_hard.st_ino, (unsigned long)st_orig.st_nlink, rl, dir_ok);
    emit("ext4_cross", "verify_cross", ok ? "PASS" : "FAIL", ok ? 0 : -1, 0, det);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    const char *mode = "suite";
    const char *root = "/tmp/fs_test";
    const char *fstype = "tmpfs";
    const char *lower = "";
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
        else if (strcmp(argv[i], "--root") == 0 && i + 1 < argc) root = argv[++i];
        else if (strcmp(argv[i], "--fstype") == 0 && i + 1 < argc) fstype = argv[++i];
        else if (strcmp(argv[i], "--lower") == 0 && i + 1 < argc) lower = argv[++i];
    }
    if (strcmp(mode, "write-cross") == 0) return write_cross(root);
    if (strcmp(mode, "verify-cross") == 0) return verify_cross(root);

    int dfd = open(root, O_RDONLY | O_DIRECTORY);
    if (dfd < 0) {
        emit(fstype, "open_root", "FAIL", -1, errno, root);
        return 1;
    }
    test_open_flags(fstype, dfd);
    test_openat2(fstype, dfd);
    test_pread_pwrite_vectored(fstype, dfd);
    test_lseek_sparse_truncate(fstype, dfd);
    test_fallocate(fstype, dfd);
    test_copy_file_range_and_mmap(fstype, dfd);
    test_links_rename_dir_statx_xattr(fstype, dfd);
    test_locks(fstype, dfd);
    if (strcmp(fstype, "overlayfs") == 0 && lower[0] != '\0') {
        test_overlay_specific(dfd, lower);
    }
    close(dfd);
    return 0;
}
