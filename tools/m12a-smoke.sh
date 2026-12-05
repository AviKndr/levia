#!/bin/bash
# Track 8 (M12a) cross-compiled C userspace parity smoke harness.
# Exercises DRM/KMS + syncobj/vblank/leases, tracing/kprobes/perf, full eBPF
# (bounded loops + subprog, BTF, ringbuf mmap, sockmap, cgroup hook, bpffs),
# AF_ALG + NETLINK_CRYPTO + /proc/crypto, driver model + NETLINK_KOBJECT_UEVENT,
# zram (comp_algorithm, disksize, rw, mm_stat, reset), and rtc0/vcs1+VT/kmsg/random/module sysfs.
#
# Usage:
#   [IMAGE=...] [LOG_OUT=...] [TIMEOUT=180] [ACCEL=hvf|tcg] tools/m12a-smoke.sh
#   COMPILE_ONLY=1 tools/m12a-smoke.sh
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
  echo "m12a-smoke: ERROR: cannot locate vm directory" >&2
  exit 1
fi

CC_MUSL="${CC_MUSL:-$KTREE/avos/tools/aarch64-linux-musl-gcc}"
SYSROOT_INC="${SYSROOT_INC:-$VM/sysroot/usr/include}"
TIMEOUT_S="${TIMEOUT:-180}"
ACCEL="${ACCEL:-hvf}"
CPU=host
[ "$ACCEL" = "tcg" ] && CPU=max,pauth-impdef=on
OUT="${OUT_DIR:-$(mktemp -d /tmp/avos_m12a_smoke.XXXXXX)}"
if [ -z "${OUT_DIR:-}" ]; then
  trap 'rm -rf "$OUT"' EXIT
fi

cat > "$OUT/m12a_smoke.c" <<'EOF'
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/bpf.h>
#include <linux/btf.h>
#include <linux/cryptouser.h>
#include <linux/if_alg.h>
#include <linux/kd.h>
#include <linux/netlink.h>
#include <linux/perf_event.h>
#include <linux/random.h>
#include <linux/rtc.h>
#include <linux/vt.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/klog.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <unistd.h>
#include <drm/drm.h>
#include <drm/drm_fourcc.h>
#include <drm/drm_mode.h>

#ifndef SOL_ALG
#define SOL_ALG 279
#endif
#ifndef NETLINK_CRYPTO
#define NETLINK_CRYPTO 21
#endif
#ifndef CRYPTO_MSG_GETALG
#define CRYPTO_MSG_GETALG 0x13
#endif
#ifndef BPF_PSEUDO_CALL
#define BPF_PSEUDO_CALL 1
#endif
#ifndef BPF_MAP_TYPE_SOCKMAP
#define BPF_MAP_TYPE_SOCKMAP 15
#endif
#ifndef BPF_MAP_TYPE_RINGBUF
#define BPF_MAP_TYPE_RINGBUF 27
#endif
#ifndef BPF_CGROUP_INET_SOCK_CREATE
#define BPF_CGROUP_INET_SOCK_CREATE 2
#endif
#ifndef BPF_PROG_TYPE_SOCKET_FILTER
#define BPF_PROG_TYPE_SOCKET_FILTER 1
#endif
#ifndef BPF_PROG_TYPE_CGROUP_SOCK
#define BPF_PROG_TYPE_CGROUP_SOCK 9
#endif

static int fail(const char *msg) {
    fprintf(stderr, "M12A_FAIL: %s (errno=%d: %s)\n", msg, errno, strerror(errno));
    return 1;
}

static int read_file_str(const char *path, char *buf, size_t cap) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    ssize_t n = read(fd, buf, cap - 1);
    close(fd);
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

static uint32_t find_drm_prop_id(int fd, uint32_t obj_id, uint32_t obj_type, const char *name) {
    struct drm_mode_obj_get_properties gp;
    memset(&gp, 0, sizeof(gp));
    gp.obj_id = obj_id;
    gp.obj_type = obj_type;
    if (ioctl(fd, DRM_IOCTL_MODE_OBJ_GETPROPERTIES, &gp) != 0 || gp.count_props == 0) {
        return 0;
    }
    uint32_t cnt = gp.count_props;
    if (cnt > 64) cnt = 64;
    uint32_t pids[64];
    uint64_t pvals[64];
    memset(pids, 0, sizeof(pids));
    memset(pvals, 0, sizeof(pvals));
    gp.props_ptr = (uint64_t)(uintptr_t)pids;
    gp.prop_values_ptr = (uint64_t)(uintptr_t)pvals;
    gp.count_props = cnt;
    if (ioctl(fd, DRM_IOCTL_MODE_OBJ_GETPROPERTIES, &gp) != 0) {
        return 0;
    }
    for (uint32_t i = 0; i < cnt; i++) {
        struct drm_mode_get_property p;
        memset(&p, 0, sizeof(p));
        p.prop_id = pids[i];
        if (ioctl(fd, DRM_IOCTL_MODE_GETPROPERTY, &p) == 0) {
            if (strcmp(p.name, name) == 0) {
                return pids[i];
            }
        }
    }
    return 0;
}

static int test_drm_kms(void) {
    struct stat st;
    if (stat("/sys/class/drm/card0-Virtual-1", &st) != 0) {
        return fail("missing /sys/class/drm/card0-Virtual-1");
    }
    int fd = open("/dev/dri/card0", O_RDWR | O_CLOEXEC);
    if (fd < 0) return fail("open /dev/dri/card0");

    char vname[64] = {0};
    struct drm_version ver;
    memset(&ver, 0, sizeof(ver));
    ver.name_len = sizeof(vname) - 1;
    ver.name = vname;
    if (ioctl(fd, DRM_IOCTL_VERSION, &ver) != 0 || vname[0] == '\0') {
        close(fd);
        return fail("DRM_IOCTL_VERSION");
    }

    struct drm_set_client_cap cap_uni = { .capability = DRM_CLIENT_CAP_UNIVERSAL_PLANES, .value = 1 };
    if (ioctl(fd, DRM_IOCTL_SET_CLIENT_CAP, &cap_uni) != 0) {
        close(fd);
        return fail("DRM_CLIENT_CAP_UNIVERSAL_PLANES");
    }
    struct drm_set_client_cap cap_atom = { .capability = DRM_CLIENT_CAP_ATOMIC, .value = 1 };
    if (ioctl(fd, DRM_IOCTL_SET_CLIENT_CAP, &cap_atom) != 0) {
        close(fd);
        return fail("DRM_CLIENT_CAP_ATOMIC");
    }

    struct drm_mode_card_res res;
    memset(&res, 0, sizeof(res));
    if (ioctl(fd, DRM_IOCTL_MODE_GETRESOURCES, &res) != 0 || res.count_crtcs == 0 || res.count_connectors == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_GETRESOURCES count");
    }
    uint32_t crtc_ids[16] = {0}, conn_ids[16] = {0}, enc_ids[16] = {0}, fb_ids[16] = {0};
    if (res.count_crtcs > 16) res.count_crtcs = 16;
    if (res.count_connectors > 16) res.count_connectors = 16;
    if (res.count_encoders > 16) res.count_encoders = 16;
    if (res.count_fbs > 16) res.count_fbs = 16;
    res.crtc_id_ptr = (uint64_t)(uintptr_t)crtc_ids;
    res.connector_id_ptr = (uint64_t)(uintptr_t)conn_ids;
    res.encoder_id_ptr = (uint64_t)(uintptr_t)enc_ids;
    res.fb_id_ptr = (uint64_t)(uintptr_t)fb_ids;
    if (ioctl(fd, DRM_IOCTL_MODE_GETRESOURCES, &res) != 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_GETRESOURCES fill");
    }
    uint32_t crtc_id = crtc_ids[0];
    uint32_t conn_id = conn_ids[0];

    struct drm_mode_get_connector conn;
    memset(&conn, 0, sizeof(conn));
    conn.connector_id = conn_id;
    if (ioctl(fd, DRM_IOCTL_MODE_GETCONNECTOR, &conn) != 0 || conn.count_modes == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_GETCONNECTOR count");
    }
    struct drm_mode_modeinfo modes[32];
    uint32_t props[64] = {0};
    uint64_t pvals[64] = {0};
    uint32_t cencs[16] = {0};
    if (conn.count_modes > 32) conn.count_modes = 32;
    if (conn.count_props > 64) conn.count_props = 64;
    if (conn.count_encoders > 16) conn.count_encoders = 16;
    conn.modes_ptr = (uint64_t)(uintptr_t)modes;
    conn.props_ptr = (uint64_t)(uintptr_t)props;
    conn.prop_values_ptr = (uint64_t)(uintptr_t)pvals;
    conn.encoders_ptr = (uint64_t)(uintptr_t)cencs;
    if (ioctl(fd, DRM_IOCTL_MODE_GETCONNECTOR, &conn) != 0 || conn.count_modes == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_GETCONNECTOR modes");
    }
    struct drm_mode_modeinfo mode = modes[0];
    uint32_t w = mode.hdisplay ? mode.hdisplay : 1024;
    uint32_t h = mode.vdisplay ? mode.vdisplay : 768;

    struct drm_mode_get_plane_res pres;
    memset(&pres, 0, sizeof(pres));
    if (ioctl(fd, DRM_IOCTL_MODE_GETPLANERESOURCES, &pres) != 0 || pres.count_planes == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_GETPLANERESOURCES");
    }
    uint32_t plane_ids[32] = {0};
    if (pres.count_planes > 32) pres.count_planes = 32;
    pres.plane_id_ptr = (uint64_t)(uintptr_t)plane_ids;
    if (ioctl(fd, DRM_IOCTL_MODE_GETPLANERESOURCES, &pres) != 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_GETPLANERESOURCES fill");
    }
    uint32_t primary_plane_id = plane_ids[0];
    for (uint32_t i = 0; i < pres.count_planes; i++) {
        uint32_t ptype_prop = find_drm_prop_id(fd, plane_ids[i], DRM_MODE_OBJECT_PLANE, "type");
        if (ptype_prop) {
            struct drm_mode_obj_get_properties gp;
            uint32_t gp_ids[64] = {0};
            uint64_t gp_vals[64] = {0};
            memset(&gp, 0, sizeof(gp));
            gp.obj_id = plane_ids[i];
            gp.obj_type = DRM_MODE_OBJECT_PLANE;
            gp.count_props = 64;
            gp.props_ptr = (uint64_t)(uintptr_t)gp_ids;
            gp.prop_values_ptr = (uint64_t)(uintptr_t)gp_vals;
            if (ioctl(fd, DRM_IOCTL_MODE_OBJ_GETPROPERTIES, &gp) == 0) {
                for (uint32_t k = 0; k < gp.count_props && k < 64; k++) {
                    if (gp_ids[k] == ptype_prop && gp_vals[k] == 1) {
                        primary_plane_id = plane_ids[i];
                        goto found_primary;
                    }
                }
            }
        }
    }
found_primary:;

    struct drm_mode_create_dumb cdumb;
    memset(&cdumb, 0, sizeof(cdumb));
    cdumb.width = w;
    cdumb.height = h;
    cdumb.bpp = 32;
    if (ioctl(fd, DRM_IOCTL_MODE_CREATE_DUMB, &cdumb) != 0 || cdumb.handle == 0 || cdumb.size == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_CREATE_DUMB");
    }
    struct drm_mode_map_dumb mdumb;
    memset(&mdumb, 0, sizeof(mdumb));
    mdumb.handle = cdumb.handle;
    if (ioctl(fd, DRM_IOCTL_MODE_MAP_DUMB, &mdumb) != 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_MAP_DUMB");
    }
    void *fbmem = mmap(NULL, cdumb.size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, (off_t)mdumb.offset);
    if (fbmem == MAP_FAILED) {
        close(fd);
        return fail("mmap dumb buffer");
    }
    memset(fbmem, 0x42, 4096);
    munmap(fbmem, cdumb.size);

    struct drm_mode_fb_cmd2 fbcmd;
    memset(&fbcmd, 0, sizeof(fbcmd));
    fbcmd.width = w;
    fbcmd.height = h;
    fbcmd.pixel_format = DRM_FORMAT_XRGB8888;
    fbcmd.handles[0] = cdumb.handle;
    fbcmd.pitches[0] = cdumb.pitch;
    if (ioctl(fd, DRM_IOCTL_MODE_ADDFB2, &fbcmd) != 0 || fbcmd.fb_id == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_ADDFB2");
    }

    struct drm_mode_create_blob cblob;
    memset(&cblob, 0, sizeof(cblob));
    cblob.data = (uint64_t)(uintptr_t)&mode;
    cblob.length = sizeof(mode);
    if (ioctl(fd, DRM_IOCTL_MODE_CREATEPROPBLOB, &cblob) != 0 || cblob.blob_id == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_CREATEPROPBLOB");
    }

    uint32_t p_conn_crtc = find_drm_prop_id(fd, conn_id, DRM_MODE_OBJECT_CONNECTOR, "CRTC_ID");
    uint32_t p_crtc_active = find_drm_prop_id(fd, crtc_id, DRM_MODE_OBJECT_CRTC, "ACTIVE");
    uint32_t p_crtc_mode = find_drm_prop_id(fd, crtc_id, DRM_MODE_OBJECT_CRTC, "MODE_ID");
    uint32_t p_pl_fb = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "FB_ID");
    uint32_t p_pl_crtc = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "CRTC_ID");
    uint32_t p_pl_sx = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "SRC_X");
    uint32_t p_pl_sy = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "SRC_Y");
    uint32_t p_pl_sw = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "SRC_W");
    uint32_t p_pl_sh = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "SRC_H");
    uint32_t p_pl_cx = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "CRTC_X");
    uint32_t p_pl_cy = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "CRTC_Y");
    uint32_t p_pl_cw = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "CRTC_W");
    uint32_t p_pl_ch = find_drm_prop_id(fd, primary_plane_id, DRM_MODE_OBJECT_PLANE, "CRTC_H");
    if (!p_conn_crtc || !p_crtc_active || !p_crtc_mode || !p_pl_fb || !p_pl_crtc || !p_pl_sw || !p_pl_sh || !p_pl_cw || !p_pl_ch) {
        close(fd);
        return fail("missing required DRM atomic property IDs");
    }

    uint32_t a_objs[3] = { conn_id, crtc_id, primary_plane_id };
    uint32_t a_cnts[3] = { 1, 2, 10 };
    uint32_t a_pids[13] = {
        p_conn_crtc,
        p_crtc_active, p_crtc_mode,
        p_pl_fb, p_pl_crtc, p_pl_sx, p_pl_sy, p_pl_sw, p_pl_sh, p_pl_cx, p_pl_cy, p_pl_cw, p_pl_ch
    };
    uint64_t a_pvals[13] = {
        crtc_id,
        1, cblob.blob_id,
        fbcmd.fb_id, crtc_id, 0, 0, ((uint64_t)w) << 16, ((uint64_t)h) << 16, 0, 0, w, h
    };

    struct drm_mode_atomic atom;
    memset(&atom, 0, sizeof(atom));
    atom.flags = DRM_MODE_ATOMIC_ALLOW_MODESET | DRM_MODE_ATOMIC_TEST_ONLY;
    atom.count_objs = 3;
    atom.objs_ptr = (uint64_t)(uintptr_t)a_objs;
    atom.count_props_ptr = (uint64_t)(uintptr_t)a_cnts;
    atom.props_ptr = (uint64_t)(uintptr_t)a_pids;
    atom.prop_values_ptr = (uint64_t)(uintptr_t)a_pvals;
    if (ioctl(fd, DRM_IOCTL_MODE_ATOMIC, &atom) != 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_ATOMIC TEST_ONLY");
    }
    atom.flags = DRM_MODE_ATOMIC_ALLOW_MODESET;
    if (ioctl(fd, DRM_IOCTL_MODE_ATOMIC, &atom) != 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_ATOMIC modeset commit");
    }

    /* WAIT_VBLANK on active CRTC */
    union drm_wait_vblank vbl;
    memset(&vbl, 0, sizeof(vbl));
    vbl.request.type = _DRM_VBLANK_RELATIVE;
    vbl.request.sequence = 1;
    if (ioctl(fd, DRM_IOCTL_WAIT_VBLANK, &vbl) != 0) {
        close(fd);
        return fail("DRM_IOCTL_WAIT_VBLANK");
    }

    /* SYNCOBJ binary + timeline lifecycle */
    struct drm_syncobj_create sc;
    memset(&sc, 0, sizeof(sc));
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_CREATE, &sc) != 0 || sc.handle == 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_CREATE");
    }
    struct drm_syncobj_array sa = { .handles = (uint64_t)(uintptr_t)&sc.handle, .count_handles = 1, .pad = 0 };
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_SIGNAL, &sa) != 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_SIGNAL");
    }
    struct drm_syncobj_wait sw;
    memset(&sw, 0, sizeof(sw));
    sw.handles = (uint64_t)(uintptr_t)&sc.handle;
    sw.count_handles = 1;
    sw.flags = DRM_SYNCOBJ_WAIT_FLAGS_WAIT_ALL;
    sw.timeout_nsec = 1000000000LL;
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_WAIT, &sw) != 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_WAIT");
    }
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_RESET, &sa) != 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_RESET");
    }
    uint64_t pt = 42;
    struct drm_syncobj_timeline_array tla = { .handles = (uint64_t)(uintptr_t)&sc.handle, .points = (uint64_t)(uintptr_t)&pt, .count_handles = 1, .flags = 0 };
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL, &tla) != 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL");
    }
    struct drm_syncobj_timeline_wait tlw;
    memset(&tlw, 0, sizeof(tlw));
    tlw.handles = (uint64_t)(uintptr_t)&sc.handle;
    tlw.points = (uint64_t)(uintptr_t)&pt;
    tlw.count_handles = 1;
    tlw.flags = DRM_SYNCOBJ_WAIT_FLAGS_WAIT_ALL;
    tlw.timeout_nsec = 1000000000LL;
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT, &tlw) != 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT");
    }
    struct drm_syncobj_destroy sd = { .handle = sc.handle, .pad = 0 };
    if (ioctl(fd, DRM_IOCTL_SYNCOBJ_DESTROY, &sd) != 0) {
        close(fd);
        return fail("DRM_IOCTL_SYNCOBJ_DESTROY");
    }

    /* Lease create + revoke */
    uint32_t lease_objs[3] = { conn_id, crtc_id, primary_plane_id };
    struct drm_mode_create_lease cl;
    memset(&cl, 0, sizeof(cl));
    cl.object_ids = (uint64_t)(uintptr_t)lease_objs;
    cl.object_count = 3;
    cl.flags = O_CLOEXEC;
    if (ioctl(fd, DRM_IOCTL_MODE_CREATE_LEASE, &cl) != 0 || cl.lessee_id == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_CREATE_LEASE");
    }
    struct drm_mode_revoke_lease rl = { .lessee_id = cl.lessee_id };
    if (ioctl(fd, DRM_IOCTL_MODE_REVOKE_LEASE, &rl) != 0) {
        if (cl.fd >= 3) close((int)cl.fd);
        close(fd);
        return fail("DRM_IOCTL_MODE_REVOKE_LEASE");
    }
    if (cl.fd >= 3) close((int)cl.fd);

    /* Clean up secondary propblob (create a temporary blob so CRTC MODE_ID stays intact or destroy after) */
    struct drm_mode_create_blob tmpb;
    uint32_t tmp_data[4] = { 1, 2, 3, 4 };
    memset(&tmpb, 0, sizeof(tmpb));
    tmpb.data = (uint64_t)(uintptr_t)tmp_data;
    tmpb.length = sizeof(tmp_data);
    if (ioctl(fd, DRM_IOCTL_MODE_CREATEPROPBLOB, &tmpb) != 0 || tmpb.blob_id == 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_CREATEPROPBLOB tmp");
    }
    struct drm_mode_destroy_blob db = { .blob_id = tmpb.blob_id };
    if (ioctl(fd, DRM_IOCTL_MODE_DESTROYPROPBLOB, &db) != 0) {
        close(fd);
        return fail("DRM_IOCTL_MODE_DESTROYPROPBLOB");
    }
    close(fd);
    printf("M12A_PASS: drm_kms driver=%s mode=%ux%u syncobj_tl=ok lease=%u\n", vname, w, h, cl.lessee_id);
    return 0;
}

static int test_tracing_perf(void) {
    char ksyms[512] = {0};
    int kfd = open("/proc/kallsyms", O_RDONLY);
    if (kfd < 0) return fail("open /proc/kallsyms");
    ssize_t kn = read(kfd, ksyms, sizeof(ksyms) - 1);
    close(kfd);
    if (kn <= 0 || strchr(ksyms, ' ') == NULL) {
        return fail("/proc/kallsyms empty or malformed");
    }

    char tracers[256] = {0};
    if (read_file_str("/sys/kernel/tracing/available_tracers", tracers, sizeof(tracers)) <= 0) {
        return fail("read available_tracers");
    }
    if (strstr(tracers, "function") == NULL) {
        return fail("available_tracers missing function");
    }
    if (write_file_str("/sys/kernel/tracing/current_tracer", "function\n", 0) != 0) {
        return fail("set current_tracer function");
    }
    if (strstr(tracers, "function_graph") != NULL) {
        if (write_file_str("/sys/kernel/tracing/current_tracer", "function_graph\n", 0) != 0) {
            return fail("set current_tracer function_graph");
        }
    }
    if (write_file_str("/sys/kernel/tracing/current_tracer", "nop\n", 0) != 0) {
        return fail("reset current_tracer nop");
    }

    /* kprobe lifecycle */
    if (write_file_str("/sys/kernel/tracing/kprobe_events", "p:m12a_kp do_sys_openat2\n", 1) != 0) {
        return fail("register kprobe_events m12a_kp");
    }
    if (write_file_str("/sys/kernel/tracing/events/kprobes/m12a_kp/enable", "1\n", 0) != 0) {
        return fail("enable m12a_kp");
    }
    if (write_file_str("/sys/kernel/tracing/tracing_on", "1\n", 0) != 0) {
        return fail("tracing_on");
    }
    /* trigger openat2 */
    int tmpfd = open("/proc/version", O_RDONLY);
    if (tmpfd >= 0) close(tmpfd);

    char tbuf[1024] = {0};
    if (read_file_str("/sys/kernel/tracing/trace", tbuf, sizeof(tbuf)) <= 0) {
        return fail("read /sys/kernel/tracing/trace");
    }
    int tpfd = open("/sys/kernel/tracing/trace_pipe", O_RDONLY | O_NONBLOCK);
    if (tpfd < 0) return fail("open trace_pipe");
    char tpbuf[256];
    ssize_t tpn = read(tpfd, tpbuf, sizeof(tpbuf));
    if (tpn < 0 && errno != EAGAIN && errno != EWOULDBLOCK) {
        close(tpfd);
        return fail("read trace_pipe nonblock");
    }
    close(tpfd);

    (void)write_file_str("/sys/kernel/tracing/events/kprobes/m12a_kp/enable", "0\n", 0);
    if (write_file_str("/sys/kernel/tracing/kprobe_events", "-:m12a_kp\n", 1) != 0) {
        return fail("delete kprobe_events m12a_kp");
    }

    /* perf_event_open software counter + mmap + read */
    struct perf_event_attr pa;
    memset(&pa, 0, sizeof(pa));
    pa.type = PERF_TYPE_SOFTWARE;
    pa.size = sizeof(pa);
    pa.config = PERF_COUNT_SW_TASK_CLOCK;
    pa.disabled = 0;
    int pfd = (int)syscall(SYS_perf_event_open, &pa, 0, -1, -1, PERF_FLAG_FD_CLOEXEC);
    if (pfd < 0) return fail("perf_event_open");
    void *pmap = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_SHARED, pfd, 0);
    if (pmap == MAP_FAILED) {
        close(pfd);
        return fail("mmap perf_event");
    }
    volatile uint64_t spin = 0;
    for (int i = 0; i < 200000; i++) spin += (uint64_t)i;
    (void)spin;
    uint64_t pval = 0;
    if (read(pfd, &pval, sizeof(pval)) != (ssize_t)sizeof(pval) || pval == 0) {
        munmap(pmap, 8192);
        close(pfd);
        return fail("read perf_event count == 0");
    }
    munmap(pmap, 8192);
    close(pfd);
    printf("M12A_PASS: tracing_perf kallsyms=%zd perf_task_clock_ns=%llu\n", kn, (unsigned long long)pval);
    return 0;
}

static long sys_bpf(int cmd, union bpf_attr *attr, unsigned int size) {
    return syscall(SYS_bpf, cmd, attr, size);
}

#define INSN_RAW(c, d, s, o, i) ((struct bpf_insn){ .code = (c), .dst_reg = (d), .src_reg = (s), .off = (o), .imm = (i) })

static int test_ebpf_full(void) {
    /* 1. Bounded loop + BPF_PSEUDO_CALL subprogram */
    struct bpf_insn prog1[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 1, 0, 0, 0),      /* r1 = 0 (sum) */
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 2, 0, 0, 3),      /* r2 = 3 (cnt) */
        INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 2, 0, 3, 0),        /* if r2 == 0 goto +3 (pc 6) */
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_X, 1, 2, 0, 0),      /* r1 += r2 */
        INSN_RAW(BPF_ALU64 | BPF_SUB | BPF_K, 2, 0, 0, 1),      /* r2 -= 1 */
        INSN_RAW(BPF_JMP | BPF_JA, 0, 0, -4, 0),                /* goto pc 2 */
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 1), /* call pc 8 */
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        /* subprog at pc 8: r0 = r1 + 10 */
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 0, 1, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 0, 0, 0, 10),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    union bpf_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.prog_type = BPF_PROG_TYPE_SOCKET_FILTER;
    attr.insn_cnt = sizeof(prog1) / sizeof(prog1[0]);
    attr.insns = (uint64_t)(uintptr_t)prog1;
    attr.license = (uint64_t)(uintptr_t)"GPL";
    int p1 = (int)sys_bpf(BPF_PROG_LOAD, &attr, sizeof(attr));
    if (p1 < 0) return fail("BPF_PROG_LOAD bounded_loop + subprog");

    /* 2. Minimal BTF load */
    uint8_t btf[24 + 16 + 5];
    memset(btf, 0, sizeof(btf));
    struct btf_header *bh = (struct btf_header *)btf;
    bh->magic = BTF_MAGIC;
    bh->version = BTF_VERSION;
    bh->hdr_len = 24;
    bh->type_off = 0;
    bh->type_len = 16;
    bh->str_off = 16;
    bh->str_len = 5;
    struct btf_type *bt = (struct btf_type *)(btf + 24);
    bt->name_off = 1;
    bt->info = (BTF_KIND_INT << 24);
    bt->size = 4;
    *(uint32_t *)(btf + 24 + 12) = (32U); /* 32-bit int encoding */
    memcpy(btf + 24 + 16, "\0int\0", 5);
    memset(&attr, 0, sizeof(attr));
    attr.btf = (uint64_t)(uintptr_t)btf;
    attr.btf_size = sizeof(btf);
    int btffd = (int)sys_bpf(BPF_BTF_LOAD, &attr, sizeof(attr));
    if (btffd < 0) { close(p1); return fail("BPF_BTF_LOAD"); }

    /* 3. Ringbuf map + mmap */
    memset(&attr, 0, sizeof(attr));
    attr.map_type = BPF_MAP_TYPE_RINGBUF;
    attr.key_size = 0;
    attr.value_size = 0;
    attr.max_entries = 4096;
    int rbfd = (int)sys_bpf(BPF_MAP_CREATE, &attr, sizeof(attr));
    if (rbfd < 0) { close(btffd); close(p1); return fail("BPF_MAP_CREATE RINGBUF"); }
    void *rb_cons = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, rbfd, 0);
    if (rb_cons == MAP_FAILED) { close(rbfd); close(btffd); close(p1); return fail("mmap ringbuf cons"); }
    void *rb_prod = mmap(NULL, 4096 + 2 * 4096, PROT_READ, MAP_SHARED, rbfd, 4096);
    if (rb_prod == MAP_FAILED) { munmap(rb_cons, 4096); close(rbfd); close(btffd); close(p1); return fail("mmap ringbuf prod"); }
    munmap(rb_prod, 4096 + 2 * 4096);
    munmap(rb_cons, 4096);

    /* 4. Sockmap create */
    memset(&attr, 0, sizeof(attr));
    attr.map_type = BPF_MAP_TYPE_SOCKMAP;
    attr.key_size = 4;
    attr.value_size = 4;
    attr.max_entries = 4;
    int smfd = (int)sys_bpf(BPF_MAP_CREATE, &attr, sizeof(attr));
    if (smfd < 0) { close(rbfd); close(btffd); close(p1); return fail("BPF_MAP_CREATE SOCKMAP"); }

    /* 5. bpffs pin + get */
    memset(&attr, 0, sizeof(attr));
    attr.pathname = (uint64_t)(uintptr_t)"/sys/fs/bpf/m12a_sm";
    attr.bpf_fd = (uint32_t)smfd;
    if (sys_bpf(BPF_OBJ_PIN, &attr, sizeof(attr)) != 0) {
        close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("BPF_OBJ_PIN /sys/fs/bpf/m12a_sm");
    }
    memset(&attr, 0, sizeof(attr));
    attr.pathname = (uint64_t)(uintptr_t)"/sys/fs/bpf/m12a_sm";
    int smfd2 = (int)sys_bpf(BPF_OBJ_GET, &attr, sizeof(attr));
    if (smfd2 < 0) {
        close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("BPF_OBJ_GET /sys/fs/bpf/m12a_sm");
    }
    close(smfd2);
    unlink("/sys/fs/bpf/m12a_sm");

    /* 6. Cgroup v2 sock_create attach returning 0 -> socket EPERM, detach -> ok */
    struct bpf_insn cg_deny[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    memset(&attr, 0, sizeof(attr));
    attr.prog_type = BPF_PROG_TYPE_CGROUP_SOCK;
    attr.expected_attach_type = BPF_CGROUP_INET_SOCK_CREATE;
    attr.insn_cnt = 2;
    attr.insns = (uint64_t)(uintptr_t)cg_deny;
    attr.license = (uint64_t)(uintptr_t)"GPL";
    int cgp = (int)sys_bpf(BPF_PROG_LOAD, &attr, sizeof(attr));
    if (cgp < 0) {
        close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("BPF_PROG_LOAD CGROUP_SOCK");
    }
    int cgfd = open("/sys/fs/cgroup", O_RDONLY | O_DIRECTORY);
    if (cgfd < 0) {
        close(cgp); close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("open /sys/fs/cgroup");
    }
    memset(&attr, 0, sizeof(attr));
    attr.target_fd = (uint32_t)cgfd;
    attr.attach_bpf_fd = (uint32_t)cgp;
    attr.attach_type = BPF_CGROUP_INET_SOCK_CREATE;
    if (sys_bpf(BPF_PROG_ATTACH, &attr, sizeof(attr)) != 0) {
        close(cgfd); close(cgp); close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("BPF_PROG_ATTACH CGROUP_INET_SOCK_CREATE");
    }
    int blocked_sk = socket(AF_INET, SOCK_DGRAM, 0);
    int saved_errno = errno;
    memset(&attr, 0, sizeof(attr));
    attr.target_fd = (uint32_t)cgfd;
    attr.attach_bpf_fd = (uint32_t)cgp;
    attr.attach_type = BPF_CGROUP_INET_SOCK_CREATE;
    (void)sys_bpf(BPF_PROG_DETACH, &attr, sizeof(attr));
    close(cgfd);
    close(cgp);
    if (blocked_sk >= 0 || saved_errno != EPERM) {
        if (blocked_sk >= 0) close(blocked_sk);
        close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("cgroup sock_create hook did not return EPERM");
    }
    int ok_sk = socket(AF_INET, SOCK_DGRAM, 0);
    if (ok_sk < 0) {
        close(smfd); close(rbfd); close(btffd); close(p1);
        return fail("socket after cgroup prog detach failed");
    }
    close(ok_sk);
    close(smfd);
    close(rbfd);
    close(btffd);
    close(p1);
    printf("M12A_PASS: ebpf_full loop_subprog=ok btf=ok ringbuf_mmap=ok sockmap=ok bpffs=ok cg_sock=ok\n");
    return 0;
}

static int af_alg_sendmsg(int fd, uint32_t op, const void *iv, size_t ivlen, uint32_t assoclen, int has_assoclen, const void *in, size_t inlen) {
    struct iovec iov = { .iov_base = (void *)in, .iov_len = inlen };
    char cbuf[256];
    memset(cbuf, 0, sizeof(cbuf));
    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = cbuf;
    msg.msg_controllen = sizeof(cbuf);

    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    size_t used = 0;
    cm->cmsg_level = SOL_ALG;
    cm->cmsg_type = ALG_SET_OP;
    cm->cmsg_len = CMSG_LEN(sizeof(uint32_t));
    memcpy(CMSG_DATA(cm), &op, sizeof(uint32_t));
    used += CMSG_SPACE(sizeof(uint32_t));

    if (iv && ivlen > 0) {
        cm = (struct cmsghdr *)(cbuf + used);
        cm->cmsg_level = SOL_ALG;
        cm->cmsg_type = ALG_SET_IV;
        cm->cmsg_len = CMSG_LEN(sizeof(struct af_alg_iv) + ivlen);
        struct af_alg_iv *aiv = (struct af_alg_iv *)CMSG_DATA(cm);
        aiv->ivlen = (uint32_t)ivlen;
        memcpy(aiv->iv, iv, ivlen);
        used += CMSG_SPACE(sizeof(struct af_alg_iv) + ivlen);
    }
    if (has_assoclen) {
        cm = (struct cmsghdr *)(cbuf + used);
        cm->cmsg_level = SOL_ALG;
        cm->cmsg_type = ALG_SET_AEAD_ASSOCLEN;
        cm->cmsg_len = CMSG_LEN(sizeof(uint32_t));
        memcpy(CMSG_DATA(cm), &assoclen, sizeof(uint32_t));
        used += CMSG_SPACE(sizeof(uint32_t));
    }
    msg.msg_controllen = used;
    return (sendmsg(fd, &msg, 0) == (ssize_t)inlen) ? 0 : -1;
}

static int test_crypto_af_alg(void) {
    char pcrypto[2048] = {0};
    if (read_file_str("/proc/crypto", pcrypto, sizeof(pcrypto)) <= 0 || strstr(pcrypto, "name") == NULL) {
        return fail("/proc/crypto empty or malformed");
    }
    char pver[256] = {0};
    int is_rust = (read_file_str("/proc/version", pver, sizeof(pver)) > 0 && strstr(pver, "-rust") != NULL);

    /* 0. AF_ALG rng/stdrng (on C, only available if CRYPTO_DRBG is built) */
    int tfm = socket(AF_ALG, SOCK_SEQPACKET, 0);
    if (tfm < 0) return fail("socket AF_ALG rng");
    struct sockaddr_alg sa;
    memset(&sa, 0, sizeof(sa));
    sa.salg_family = AF_ALG;
    strcpy((char *)sa.salg_type, "rng");
    strcpy((char *)sa.salg_name, "stdrng");
    if (bind(tfm, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        if (!is_rust && errno == ENOENT) {
            close(tfm);
            goto check_hash;
        }
        close(tfm);
        return fail("bind AF_ALG stdrng");
    }
    int opfd = accept(tfm, NULL, NULL);
    if (opfd < 0) { close(tfm); return fail("accept AF_ALG stdrng"); }
    uint8_t rnd[32] = {0};
    if (read(opfd, rnd, sizeof(rnd)) != (ssize_t)sizeof(rnd)) { close(opfd); close(tfm); return fail("read AF_ALG stdrng"); }
    int nz = 0;
    for (int i = 0; i < 32; i++) nz |= rnd[i];
    close(opfd);
    close(tfm);
    if (!nz) return fail("AF_ALG stdrng returned all zeros");

check_hash:;
    /* 1. sha256("abc"), cbc(aes), gcm(aes) (mandatory on Lane B; conditional on C if algif_hash absent) */
    const char *full_status = "ok";
    tfm = socket(AF_ALG, SOCK_SEQPACKET, 0);
    if (tfm < 0) return fail("socket AF_ALG hash");
    memset(&sa, 0, sizeof(sa));
    sa.salg_family = AF_ALG;
    strcpy((char *)sa.salg_type, "hash");
    strcpy((char *)sa.salg_name, "sha256");
    if (bind(tfm, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        if (!is_rust && errno == ENOENT) {
            close(tfm);
            full_status = "c_not_configured";
            goto do_nl_crypto;
        }
        close(tfm);
        return fail("bind AF_ALG sha256");
    }
    static const uint8_t exp_sha256[32] = {
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
        0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
        0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
    };
    opfd = accept(tfm, NULL, NULL);
    if (opfd < 0) { close(tfm); return fail("accept AF_ALG sha256"); }
    if (write(opfd, "abc", 3) != 3) { close(opfd); close(tfm); return fail("write AF_ALG sha256"); }
    uint8_t dig[32] = {0};
    if (read(opfd, dig, 32) != 32 || memcmp(dig, exp_sha256, 32) != 0) {
        close(opfd); close(tfm);
        return fail("AF_ALG sha256 digest mismatch");
    }
    close(opfd);
    close(tfm);

    /* 2. cbc(aes) roundtrip */
    uint8_t key16[16] = { 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 };
    uint8_t iv16[16] = { 1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4 };
    uint8_t pt[16] = { 'A','V','O','S','M','1','2','A','C','B','C','T','E','S','T','!' };
    uint8_t ct[16] = {0}, dec[16] = {0};
    tfm = socket(AF_ALG, SOCK_SEQPACKET, 0);
    if (tfm < 0) return fail("socket AF_ALG skcipher");
    memset(&sa, 0, sizeof(sa));
    sa.salg_family = AF_ALG;
    strcpy((char *)sa.salg_type, "skcipher");
    strcpy((char *)sa.salg_name, "cbc(aes)");
    if (bind(tfm, (struct sockaddr *)&sa, sizeof(sa)) != 0) { close(tfm); return fail("bind cbc(aes)"); }
    if (setsockopt(tfm, SOL_ALG, ALG_SET_KEY, key16, sizeof(key16)) != 0) { close(tfm); return fail("ALG_SET_KEY cbc(aes)"); }
    opfd = accept(tfm, NULL, NULL);
    if (opfd < 0) { close(tfm); return fail("accept cbc(aes)"); }
    if (af_alg_sendmsg(opfd, ALG_OP_ENCRYPT, iv16, 16, 0, 0, pt, 16) != 0 || read(opfd, ct, 16) != 16) {
        close(opfd); close(tfm);
        return fail("AF_ALG cbc(aes) encrypt");
    }
    if (memcmp(ct, pt, 16) == 0) { close(opfd); close(tfm); return fail("AF_ALG cbc(aes) not encrypted"); }
    close(opfd);
    opfd = accept(tfm, NULL, NULL);
    if (opfd < 0) { close(tfm); return fail("accept cbc(aes) dec"); }
    if (af_alg_sendmsg(opfd, ALG_OP_DECRYPT, iv16, 16, 0, 0, ct, 16) != 0 || read(opfd, dec, 16) != 16 || memcmp(dec, pt, 16) != 0) {
        close(opfd); close(tfm);
        return fail("AF_ALG cbc(aes) decrypt mismatch");
    }
    close(opfd);
    close(tfm);

    /* 3. aead gcm(aes) roundtrip (4-byte AAD + 16-byte PT + 16-byte tag) */
    uint8_t iv12[12] = { 9,8,7,6,5,4,3,2,1,0,11,12 };
    uint8_t aead_in[20];
    memcpy(aead_in, "AAD1", 4);
    memcpy(aead_in + 4, pt, 16);
    uint8_t aead_out[36] = {0}, aead_dec[20] = {0};
    uint32_t authsz = 16;
    tfm = socket(AF_ALG, SOCK_SEQPACKET, 0);
    if (tfm < 0) return fail("socket AF_ALG aead");
    memset(&sa, 0, sizeof(sa));
    sa.salg_family = AF_ALG;
    strcpy((char *)sa.salg_type, "aead");
    strcpy((char *)sa.salg_name, "gcm(aes)");
    if (bind(tfm, (struct sockaddr *)&sa, sizeof(sa)) != 0) { close(tfm); return fail("bind gcm(aes)"); }
    if (setsockopt(tfm, SOL_ALG, ALG_SET_KEY, key16, sizeof(key16)) != 0) { close(tfm); return fail("ALG_SET_KEY gcm(aes)"); }
    if (setsockopt(tfm, SOL_ALG, ALG_SET_AEAD_AUTHSIZE, &authsz, sizeof(authsz)) != 0) { close(tfm); return fail("ALG_SET_AEAD_AUTHSIZE"); }
    opfd = accept(tfm, NULL, NULL);
    if (opfd < 0) { close(tfm); return fail("accept gcm(aes)"); }
    if (af_alg_sendmsg(opfd, ALG_OP_ENCRYPT, iv12, 12, 4, 1, aead_in, 20) != 0 || read(opfd, aead_out, 36) != 36) {
        close(opfd); close(tfm);
        return fail("AF_ALG gcm(aes) encrypt");
    }
    memcpy(aead_out, "AAD1", 4);
    close(opfd);
    opfd = accept(tfm, NULL, NULL);
    if (opfd < 0) { close(tfm); return fail("accept gcm(aes) dec"); }
    if (af_alg_sendmsg(opfd, ALG_OP_DECRYPT, iv12, 12, 4, 1, aead_out, 36) != 0 ||
        read(opfd, aead_dec, 20) != 20 || memcmp(aead_dec + 4, pt, 16) != 0) {
        close(opfd); close(tfm);
        return fail("AF_ALG gcm(aes) decrypt mismatch");
    }
    close(opfd);
    close(tfm);

do_nl_crypto:;
    /* 4. NETLINK_CRYPTO CRYPTO_MSG_GETALG */
    int nlfd = socket(AF_NETLINK, SOCK_RAW, NETLINK_CRYPTO);
    if (nlfd < 0) return fail("socket NETLINK_CRYPTO");
    struct sockaddr_nl nla;
    memset(&nla, 0, sizeof(nla));
    nla.nl_family = AF_NETLINK;
    if (bind(nlfd, (struct sockaddr *)&nla, sizeof(nla)) != 0) { close(nlfd); return fail("bind NETLINK_CRYPTO"); }
    struct {
        struct nlmsghdr nh;
        struct crypto_user_alg alg;
    } req;
    memset(&req, 0, sizeof(req));
    req.nh.nlmsg_len = NLMSG_LENGTH(sizeof(req.alg));
    req.nh.nlmsg_type = CRYPTO_MSG_GETALG;
    req.nh.nlmsg_flags = NLM_F_REQUEST | NLM_F_DUMP;
    req.nh.nlmsg_seq = 1;
    if (send(nlfd, &req, req.nh.nlmsg_len, 0) != (ssize_t)req.nh.nlmsg_len) {
        close(nlfd);
        return fail("send NETLINK_CRYPTO GETALG");
    }
    uint8_t nlrsp[1024];
    ssize_t nlr = recv(nlfd, nlrsp, sizeof(nlrsp), 0);
    close(nlfd);
    if (nlr < (ssize_t)sizeof(struct nlmsghdr)) return fail("recv NETLINK_CRYPTO");
    struct nlmsghdr *rh = (struct nlmsghdr *)nlrsp;
    if (rh->nlmsg_type != CRYPTO_MSG_GETALG) return fail("NETLINK_CRYPTO unexpected nlmsg_type");

    printf("M12A_PASS: crypto_af_alg rng=ok full_af_alg=%s nl_crypto=ok\n", full_status);
    return 0;
}

static int test_driver_model(void) {
    struct stat st;
    if (stat("/sys/bus/pci/devices", &st) != 0 ||
        stat("/sys/bus/virtio/devices", &st) != 0 ||
        stat("/sys/bus/platform/devices", &st) != 0) {
        return fail("missing /sys/bus/{pci,virtio,platform}/devices");
    }
    if (stat("/sys/firmware/qemu_fw_cfg", &st) != 0) {
        return fail("missing /sys/firmware/qemu_fw_cfg");
    }

    int ufd = socket(AF_NETLINK, SOCK_RAW, NETLINK_KOBJECT_UEVENT);
    if (ufd < 0) return fail("socket NETLINK_KOBJECT_UEVENT");
    struct sockaddr_nl nla;
    memset(&nla, 0, sizeof(nla));
    nla.nl_family = AF_NETLINK;
    nla.nl_groups = 1;
    if (bind(ufd, (struct sockaddr *)&nla, sizeof(nla)) != 0) {
        close(ufd);
        return fail("bind NETLINK_KOBJECT_UEVENT");
    }
    if (write_file_str("/sys/block/zram0/uevent", "change\n", 0) != 0) {
        close(ufd);
        return fail("write /sys/block/zram0/uevent");
    }
    struct pollfd pfd = { .fd = ufd, .events = POLLIN, .revents = 0 };
    if (poll(&pfd, 1, 2000) <= 0 || !(pfd.revents & POLLIN)) {
        close(ufd);
        return fail("poll timeout on NETLINK_KOBJECT_UEVENT");
    }
    char ubuf[1024];
    ssize_t un = recv(ufd, ubuf, sizeof(ubuf) - 1, 0);
    close(ufd);
    if (un <= 0) return fail("recv NETLINK_KOBJECT_UEVENT");
    ubuf[un] = '\0';
    if (strstr(ubuf, "change") == NULL || strstr(ubuf, "zram0") == NULL) {
        return fail("uevent payload missing change/zram0");
    }
    printf("M12A_PASS: driver_model buses=ok fw_cfg=ok uevent_bytes=%zd\n", un);
    return 0;
}

static int test_zram(void) {
    char algos[256] = {0};
    if (read_file_str("/sys/block/zram0/comp_algorithm", algos, sizeof(algos)) <= 0) {
        return fail("read /sys/block/zram0/comp_algorithm");
    }
    if (strstr(algos, "lz4") != NULL) {
        if (write_file_str("/sys/block/zram0/comp_algorithm", "lz4\n", 0) != 0) {
            return fail("set zram0 comp_algorithm lz4");
        }
    }
    if (write_file_str("/sys/block/zram0/disksize", "4194304\n", 0) != 0) {
        return fail("set zram0 disksize 4M");
    }
    int zfd = open("/dev/zram0", O_RDWR);
    if (zfd < 0) return fail("open /dev/zram0");
    uint8_t wbuf[4096], rbuf[4096];
    for (int i = 0; i < 4096; i++) wbuf[i] = (uint8_t)((i * 7 + (i >> 5)) & 0xff);
    if (pwrite(zfd, wbuf, 4096, 0) != 4096 || pread(zfd, rbuf, 4096, 0) != 4096 || memcmp(wbuf, rbuf, 4096) != 0) {
        close(zfd);
        return fail("zram0 pwrite/pread pattern mismatch");
    }
    close(zfd);

    char mmstat[256] = {0};
    if (read_file_str("/sys/block/zram0/mm_stat", mmstat, sizeof(mmstat)) <= 0) {
        return fail("read /sys/block/zram0/mm_stat");
    }
    unsigned long orig = 0, compr = 0, used = 0;
    if (sscanf(mmstat, "%lu %lu %lu", &orig, &compr, &used) < 3 || orig == 0) {
        return fail("zram0 mm_stat orig == 0");
    }
    if (write_file_str("/sys/block/zram0/reset", "1\n", 0) != 0) {
        return fail("write /sys/block/zram0/reset");
    }
    printf("M12A_PASS: zram orig=%lu compr=%lu used=%lu\n", orig, compr, used);
    return 0;
}

static int test_misc_devices(void) {
    /* 1. /dev/rtc0 RTC_RD_TIME */
    int rfd = open("/dev/rtc0", O_RDONLY);
    if (rfd < 0) return fail("open /dev/rtc0");
    struct rtc_time rt;
    memset(&rt, 0, sizeof(rt));
    if (ioctl(rfd, RTC_RD_TIME, &rt) != 0 || rt.tm_year < 70) {
        close(rfd);
        return fail("RTC_RD_TIME");
    }
    close(rfd);

    /* 2. /dev/vcs1 + /dev/tty1 VT_GETSTATE + KDGETMODE */
    int vfd = open("/dev/vcs1", O_RDONLY);
    if (vfd < 0) return fail("open /dev/vcs1");
    char vbuf[64];
    ssize_t vn = read(vfd, vbuf, sizeof(vbuf));
    close(vfd);
    if (vn <= 0) return fail("read /dev/vcs1");

    int tfd = open("/dev/tty1", O_RDWR | O_NOCTTY);
    if (tfd < 0) return fail("open /dev/tty1");
    struct vt_stat vst;
    memset(&vst, 0, sizeof(vst));
    if (ioctl(tfd, VT_GETSTATE, &vst) != 0 || vst.v_active < 1) {
        close(tfd);
        return fail("VT_GETSTATE");
    }
    int kmode = -1;
    if (ioctl(tfd, KDGETMODE, &kmode) != 0 || (kmode != KD_TEXT && kmode != KD_GRAPHICS)) {
        close(tfd);
        return fail("KDGETMODE");
    }
    close(tfd);

    /* 3. /dev/kmsg + syslog(10 = SYSLOG_ACTION_SIZE_BUFFER) */
    int kfd = open("/dev/kmsg", O_RDONLY | O_NONBLOCK);
    if (kfd < 0) return fail("open /dev/kmsg");
    char km[512];
    ssize_t kmn = read(kfd, km, sizeof(km));
    close(kfd);
    if (kmn <= 0) return fail("read /dev/kmsg");
    int ksz = klogctl(10 /* SYSLOG_ACTION_SIZE_BUFFER */, NULL, 0);
    if (ksz <= 0) return fail("klogctl SIZE_BUFFER");

    /* 4. /dev/random RNDGETENTCNT */
    int rnd = open("/dev/random", O_RDONLY);
    if (rnd < 0) return fail("open /dev/random");
    int ent = -1;
    if (ioctl(rnd, RNDGETENTCNT, &ent) != 0 || ent < 0) {
        close(rnd);
        return fail("RNDGETENTCNT");
    }
    close(rnd);

    /* 5. /sys/module/tcp_cubic/parameters/beta */
    char beta[64] = {0};
    if (read_file_str("/sys/module/tcp_cubic/parameters/beta", beta, sizeof(beta)) <= 0) {
        return fail("read /sys/module/tcp_cubic/parameters/beta");
    }
    printf("M12A_PASS: misc_devices rtc_yr=%d vt_act=%u kmsg_sz=%d ent=%d cubic_beta=%d\n",
           rt.tm_year + 1900, vst.v_active, ksz, ent, atoi(beta));
    return 0;
}

int main(void) {
    int errs = 0;
    if (test_drm_kms() != 0) errs++;
    if (test_tracing_perf() != 0) errs++;
    if (test_ebpf_full() != 0) errs++;
    if (test_crypto_af_alg() != 0) errs++;
    if (test_driver_model() != 0) errs++;
    if (test_zram() != 0) errs++;
    if (test_misc_devices() != 0) errs++;
    if (errs != 0) return 1;
    printf("M12A_SMOKE_ALL_PASS\n");
    return 0;
}
EOF

WORK="$OUT/initrd_root"
mkdir -p "$WORK/bin"
if [ -x "$CC_MUSL" ]; then
  "$CC_MUSL" -O2 -Wall -Werror -static -idirafter "$SYSROOT_INC" -o "$WORK/bin/m12a_smoke" "$OUT/m12a_smoke.c"
else
  echo "m12a-smoke: ERROR: missing static aarch64 musl compiler at $CC_MUSL" >&2
  exit 1
fi

if [ "${COMPILE_ONLY:-0}" = "1" ]; then
  echo "M12A_SMOKE_COMPILE_ONLY_OK binary=$WORK/bin/m12a_smoke"
  exit 0
fi

BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG="${1:-${IMAGE:-$BB/levia_kernel/image/Image}}"
if [ ! -f "$IMG" ]; then
  echo "m12a-smoke: ERROR: kernel Image not found at $IMG" >&2
  exit 1
fi

(cd "$WORK" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
"$CC_MUSL" -O2 -Wall -Werror -static -idirafter "$SYSROOT_INC" -o "$WORK/bin/m12a_smoke" "$OUT/m12a_smoke.c"

cat > "$WORK/m12a_smoke.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null || true
mount -t proc proc /proc
mount -t sysfs sysfs /sys 2>/dev/null || true
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mkdir -p /dev/pts /tmp /sys/kernel/tracing /sys/fs/bpf /sys/fs/cgroup
mount -t tmpfs tmpfs /tmp 2>/dev/null || true
mount -t tracefs tracefs /sys/kernel/tracing 2>/dev/null || true
mount -t bpf bpf /sys/fs/bpf 2>/dev/null || true
mount -t cgroup2 none /sys/fs/cgroup 2>/dev/null || true
insmod /lib/modules/intree/af_alg.ko 2>/dev/null || true
insmod /lib/modules/intree/algif_rng.ko 2>/dev/null || true

/bin/m12a_smoke
RC=$?
sync
poweroff -f
exit $RC
EOF
chmod +x "$WORK/m12a_smoke.sh"
(cd "$WORK" && find . | cpio -o -H newc --quiet | gzip -9) > "$OUT/m12a_smoke.cpio.gz"

if pgrep -ax qemu-system-aarch64 >/dev/null 2>&1; then
  echo "m12a-smoke: ERROR: stray qemu process running" >&2
  pgrep -ax qemu-system-aarch64 >&2
  exit 1
fi

LOGF="${LOG_OUT:-$OUT/m12a_smoke.log}"
rc=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M "virt,accel=$ACCEL" -cpu "$CPU" -smp 4 -m 2048 \
  -kernel "$IMG" -initrd "$OUT/m12a_smoke.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/m12a_smoke.sh panic=-1 loglevel=7" \
  -drive "file=$VM/disk.ext4,format=raw,if=none,id=d0" -device virtio-blk-pci,drive=d0 \
  -device virtio-gpu-pci,xres=1024,yres=768 \
  -device virtio-keyboard-pci -device virtio-tablet-pci \
  -device virtio-rng-pci \
  -nographic -no-reboot -snapshot </dev/null > "$LOGF" 2>&1 || rc=$?

echo "QEMU_EXIT=$rc (log=$LOGF)"
if [ "$rc" -ne 0 ]; then
  echo "FAIL - m12a-smoke QEMU_EXIT=$rc" >&2
  tail -n 50 "$LOGF" >&2
  exit 1
fi
if grep -a -qE "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel|WARNING:|lockdep:" "$LOGF"; then
  echo "FAIL - panic/oops/warning during m12a-smoke" >&2
  grep -a -n -E "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel|WARNING:|lockdep:" "$LOGF" >&2
  exit 1
fi
for tag in \
  "M12A_PASS: drm_kms" \
  "M12A_PASS: tracing_perf" \
  "M12A_PASS: ebpf_full" \
  "M12A_PASS: crypto_af_alg" \
  "M12A_PASS: driver_model" \
  "M12A_PASS: zram" \
  "M12A_PASS: misc_devices" \
  "M12A_SMOKE_ALL_PASS"
do
  grep -a -q "$tag" "$LOGF" || {
    echo "FAIL - missing expected marker: $tag" >&2
    tail -n 60 "$LOGF" >&2
    exit 1
  }
done
grep -a "M12A_" "$LOGF"
echo "M12A_SMOKE_CLEAN"
