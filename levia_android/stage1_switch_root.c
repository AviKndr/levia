#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/mount.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: switch_root <newroot> <init> [args...]\n");
        return 1;
    }
    const char *newroot = argv[1];
    if (chdir(newroot) != 0) {
        perror("switch_root: chdir(newroot)");
        return 1;
    }
    if (mount(".", "/", NULL, MS_MOVE, NULL) != 0) {
        /* Fallback for kernels whose VFS root mount cannot be MS_MOVE over itself */
        fprintf(stderr, "switch_root: MS_MOVE . -> / failed (%d), continuing with chroot\n", errno);
    }
    if (chroot(".") != 0) {
        perror("switch_root: chroot");
        return 1;
    }
    if (chdir("/") != 0) {
        perror("switch_root: chdir(/)");
        return 1;
    }
    execv(argv[2], &argv[2]);
    perror("switch_root: execv");
    return 1;
}
