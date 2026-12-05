#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/reboot.h>
#include <net/if.h>
#include <netinet/in.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void fail_bench(const char *name) {
    printf("BENCH_ERR %s %d\n", name, errno);
    fflush(stdout);
    if (!getenv("LEVIA_NO_REBOOT")) {
        syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_POWER_OFF, 0);
    }
    _exit(1);
}

static void report(const char *name, uint64_t iters, uint64_t t0, uint64_t t1) {
    uint64_t total = t1 >= t0 ? (t1 - t0) : 0;
    double per_op = iters ? ((double)total / (double)iters) : 0.0;
    printf("BENCH %s %llu %llu %.2f\n",
           name,
           (unsigned long long)iters,
           (unsigned long long)total,
           per_op);
}

static void bring_up_loopback(void) {
    int ctl = socket(AF_INET, SOCK_DGRAM, 0);
    if (ctl < 0) return;

    struct ifreq ifr;
    memset(&ifr, 0, sizeof(ifr));
    strncpy(ifr.ifr_name, "lo", IFNAMSIZ - 1);
    struct sockaddr_in *sin = (struct sockaddr_in *)&ifr.ifr_addr;
    sin->sin_family = AF_INET;
    sin->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    (void)ioctl(ctl, SIOCSIFADDR, &ifr);

    memset(&ifr, 0, sizeof(ifr));
    strncpy(ifr.ifr_name, "lo", IFNAMSIZ - 1);
    if (ioctl(ctl, SIOCGIFFLAGS, &ifr) == 0) {
        ifr.ifr_flags |= IFF_UP | IFF_RUNNING;
        (void)ioctl(ctl, SIOCSIFFLAGS, &ifr);
    }
    close(ctl);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    bring_up_loopback();

    /* 1. getpid (bypassing musl cache via direct syscall) */
    {
        const uint64_t iters = 100000;
        for (int w = 0; w < 1000; w++) {
            (void)syscall(SYS_getpid);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (syscall(SYS_getpid) <= 0) fail_bench("getpid");
        }
        uint64_t t1 = now_ns();
        report("getpid", iters, t0, t1);
    }

    /* 2. pipe_pingpong (1-byte write+read roundtrip) */
    {
        const uint64_t iters = 10000;
        int pfd[2];
        if (pipe(pfd) != 0) fail_bench("pipe_pingpong");
        char ch = 'a';
        for (int w = 0; w < 200; w++) {
            if (write(pfd[1], &ch, 1) != 1 || read(pfd[0], &ch, 1) != 1) fail_bench("pipe_pingpong");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (write(pfd[1], &ch, 1) != 1) fail_bench("pipe_pingpong");
            if (read(pfd[0], &ch, 1) != 1) fail_bench("pipe_pingpong");
        }
        uint64_t t1 = now_ns();
        close(pfd[0]);
        close(pfd[1]);
        report("pipe_pingpong", iters, t0, t1);
    }

    /* 3. open_close_tmp */
    {
        const uint64_t iters = 5000;
        int fd = open("/tmp/bench_f", O_CREAT | O_RDWR, 0600);
        if (fd < 0) fail_bench("open_close_tmp");
        close(fd);
        for (int w = 0; w < 200; w++) {
            fd = open("/tmp/bench_f", O_RDONLY);
            if (fd < 0) fail_bench("open_close_tmp");
            close(fd);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            fd = open("/tmp/bench_f", O_RDONLY);
            if (fd < 0) fail_bench("open_close_tmp");
            close(fd);
        }
        uint64_t t1 = now_ns();
        report("open_close_tmp", iters, t0, t1);
    }

    /* 4. stat_tmp */
    {
        const uint64_t iters = 20000;
        struct stat st;
        for (int w = 0; w < 500; w++) {
            if (stat("/tmp/bench_f", &st) != 0) fail_bench("stat_tmp");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (stat("/tmp/bench_f", &st) != 0) fail_bench("stat_tmp");
        }
        uint64_t t1 = now_ns();
        unlink("/tmp/bench_f");
        report("stat_tmp", iters, t0, t1);
    }

    /* 5. mmap_munmap_4k */
    {
        const uint64_t iters = 5000;
        for (int w = 0; w < 200; w++) {
            void *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) fail_bench("mmap_munmap_4k");
            *(volatile unsigned char *)p = 1;
            if (munmap(p, 4096) != 0) fail_bench("mmap_munmap_4k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            void *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) fail_bench("mmap_munmap_4k");
            *(volatile unsigned char *)p = 1;
            if (munmap(p, 4096) != 0) fail_bench("mmap_munmap_4k");
        }
        uint64_t t1 = now_ns();
        report("mmap_munmap_4k", iters, t0, t1);
    }

    /* 6. udp_loopback */
    {
        const uint64_t iters = 5000;
        int rx = socket(AF_INET, SOCK_DGRAM, 0);
        int tx = socket(AF_INET, SOCK_DGRAM, 0);
        if (rx < 0 || tx < 0) fail_bench("udp_loopback");
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        addr.sin_port = 0;
        if (bind(rx, (struct sockaddr *)&addr, sizeof(addr)) != 0) fail_bench("udp_loopback");
        socklen_t alen = sizeof(addr);
        if (getsockname(rx, (struct sockaddr *)&addr, &alen) != 0) fail_bench("udp_loopback");
        char pkt[64];
        memset(pkt, 0x5a, sizeof(pkt));
        for (int w = 0; w < 100; w++) {
            if (sendto(tx, pkt, sizeof(pkt), 0, (struct sockaddr *)&addr, alen) != sizeof(pkt)) {
                fail_bench("udp_loopback");
            }
            if (recvfrom(rx, pkt, sizeof(pkt), 0, NULL, NULL) != sizeof(pkt)) {
                fail_bench("udp_loopback");
            }
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (sendto(tx, pkt, sizeof(pkt), 0, (struct sockaddr *)&addr, alen) != sizeof(pkt)) {
                fail_bench("udp_loopback");
            }
            if (recvfrom(rx, pkt, sizeof(pkt), 0, NULL, NULL) != sizeof(pkt)) {
                fail_bench("udp_loopback");
            }
        }
        uint64_t t1 = now_ns();
        close(tx);
        close(rx);
        report("udp_loopback", iters, t0, t1);
    }

    /* 7. fork_exit_wait */
    {
        const uint64_t iters = 200;
        for (int w = 0; w < 10; w++) {
            pid_t p = fork();
            if (p < 0) fail_bench("fork_exit_wait");
            if (p == 0) _exit(0);
            int st = 0;
            if (waitpid(p, &st, 0) != p) fail_bench("fork_exit_wait");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            pid_t p = fork();
            if (p < 0) fail_bench("fork_exit_wait");
            if (p == 0) _exit(0);
            int st = 0;
            if (waitpid(p, &st, 0) != p) fail_bench("fork_exit_wait");
        }
        uint64_t t1 = now_ns();
        report("fork_exit_wait", iters, t0, t1);
    }

    /* 8. clock_gettime */
    {
        const uint64_t iters = 100000;
        struct timespec ts;
        for (int w = 0; w < 1000; w++) {
            if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) fail_bench("clock_gettime");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) fail_bench("clock_gettime");
        }
        uint64_t t1 = now_ns();
        report("clock_gettime", iters, t0, t1);
    }

    printf("BENCH_DONE\n");
    fflush(stdout);
    if (!getenv("LEVIA_NO_REBOOT")) {
        syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_POWER_OFF, 0);
    }
    return 0;
}
