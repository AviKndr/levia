use crate::{bpf, crypto, keys, landlock, perm, seccomp, selinux};

#[test]
fn test_perm_dac_and_signal() {
    let user = perm::Cred {
        uid: 1000,
        euid: 1000,
        suid: 1000,
        fsuid: 1000,
        gid: 1000,
        egid: 1000,
        sgid: 1000,
        fsgid: 1000,
        ngroups: 0,
        groups: [0u32; perm::NGROUPS_MAX],
        cap_eff: 0,
        cap_prm: 0,
        cap_inh: 0,
        cap_bnd: 0,
        userns: 0,
    };
    let mut file = vfs::Attr::default();
    file.mode = 0o600;
    file.uid = 1000;
    assert_eq!(perm::permission(&user, &file, vfs::MAY_READ, 1000, false), Ok(()));
    assert!(perm::permission(&user, &file, vfs::MAY_EXEC, 1000, false).is_err());

    let mut other = user;
    other.uid = 2000;
    other.euid = 2000;
    other.suid = 2000;
    assert!(!perm::may_signal_cred(&user, &other));
    assert!(perm::may_signal_cred(&user, &user));
}

#[test]
fn test_seccomp_landlock_bpf_and_keys() {
    let best = seccomp::eval_action_chain(&[
        seccomp::SECCOMP_RET_ALLOW,
        seccomp::SECCOMP_RET_ERRNO | 1,
        seccomp::SECCOMP_RET_KILL_PROCESS,
    ]);
    assert_eq!(best, seccomp::SECCOMP_RET_KILL_PROCESS);
    let filt = [seccomp::SockFilter {
        code: 0x06,
        jt: 0,
        jf: 0,
        k: seccomp::SECCOMP_RET_ALLOW,
    }];
    assert!(seccomp::validate_filter(&filt));

    assert!(landlock::validate_ruleset_masks(1, 0, 0).is_ok());
    assert!(landlock::check_access_layer(0b11, 0b01, 0b01).is_ok());
    assert!(landlock::check_access_layer(0b11, 0b01, 0b10).is_err());

    assert_eq!(bpf::branch_target(2, 3, 10), Some(6));
    assert_eq!(bpf::jit_calc_order(4096), Some(0));
    assert_eq!(bpf::jit_calc_order(8192), Some(1));

    assert!(keys::validate_payload_len(keys::KeyKind::User, 128).is_ok());
    assert!(keys::validate_payload_len(keys::KeyKind::Keyring, 1).is_err());
    assert!(keys::is_expired_ts(100, 100));
    assert!(!keys::is_expired_ts(0, 100));
}

fn encode_acl_v2(ver: u32, entries: &[(u16, u16, u32)]) -> alloc::vec::Vec<u8> {
    let mut b = alloc::vec::Vec::new();
    b.extend_from_slice(&ver.to_le_bytes());
    for &(tag, p, id) in entries {
        b.extend_from_slice(&tag.to_le_bytes());
        b.extend_from_slice(&p.to_le_bytes());
        b.extend_from_slice(&id.to_le_bytes());
    }
    b
}

#[test]
fn test_posix_acl_parse_validation() {
    let valid_min = encode_acl_v2(
        perm::POSIX_ACL_XATTR_VERSION,
        &[
            (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
            (perm::ACL_GROUP_OBJ, 5, perm::ACL_UNDEFINED_ID),
            (perm::ACL_OTHER, 0, perm::ACL_UNDEFINED_ID),
        ],
    );
    let parsed = perm::parse_posix_acl(&valid_min).unwrap();
    assert_eq!((parsed.user_obj, parsed.group_obj, parsed.other), (7, 5, 0));

    let bad_ver = encode_acl_v2(1, &[
        (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_GROUP_OBJ, 5, perm::ACL_UNDEFINED_ID),
        (perm::ACL_OTHER, 0, perm::ACL_UNDEFINED_ID),
    ]);
    assert!(perm::parse_posix_acl(&bad_ver).is_err());
    assert!(perm::parse_posix_acl(&[2, 0, 0]).is_err());

    let missing_mask = encode_acl_v2(perm::POSIX_ACL_XATTR_VERSION, &[
        (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_USER, 4, 1000),
        (perm::ACL_GROUP_OBJ, 5, perm::ACL_UNDEFINED_ID),
        (perm::ACL_OTHER, 0, perm::ACL_UNDEFINED_ID),
    ]);
    assert!(perm::parse_posix_acl(&missing_mask).is_err());

    let dup_user = encode_acl_v2(perm::POSIX_ACL_XATTR_VERSION, &[
        (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_USER, 4, 1000),
        (perm::ACL_USER, 6, 1000),
        (perm::ACL_GROUP_OBJ, 5, perm::ACL_UNDEFINED_ID),
        (perm::ACL_MASK, 6, perm::ACL_UNDEFINED_ID),
        (perm::ACL_OTHER, 0, perm::ACL_UNDEFINED_ID),
    ]);
    assert!(perm::parse_posix_acl(&dup_user).is_err());

    let bad_perm = encode_acl_v2(perm::POSIX_ACL_XATTR_VERSION, &[
        (perm::ACL_USER_OBJ, 8, perm::ACL_UNDEFINED_ID),
        (perm::ACL_GROUP_OBJ, 5, perm::ACL_UNDEFINED_ID),
        (perm::ACL_OTHER, 0, perm::ACL_UNDEFINED_ID),
    ]);
    assert!(perm::parse_posix_acl(&bad_perm).is_err());
}

#[test]
fn test_posix_acl_check_evaluation() {
    let acl = encode_acl_v2(perm::POSIX_ACL_XATTR_VERSION, &[
        (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_USER, 7, 1001),
        (perm::ACL_GROUP_OBJ, 0, perm::ACL_UNDEFINED_ID),
        (perm::ACL_GROUP, 6, 2002),
        (perm::ACL_MASK, 4, perm::ACL_UNDEFINED_ID), // r-- mask
        (perm::ACL_OTHER, 7, perm::ACL_UNDEFINED_ID), // permissive other (must NOT allow matched groups)
    ]);

    // Owner bypasses restrictive mask.
    assert_eq!(perm::posix_acl_check(1000, 3000, &[], 1000, 2000, &acl, vfs::MAY_READ | vfs::MAY_WRITE | vfs::MAY_EXEC), Ok(true));
    // Named user 1001 is capped by mask=4 (read only).
    assert_eq!(perm::posix_acl_check(1001, 3000, &[], 1000, 2000, &acl, vfs::MAY_READ), Ok(true));
    assert_eq!(perm::posix_acl_check(1001, 3000, &[], 1000, 2000, &acl, vfs::MAY_WRITE), Ok(false));
    // Caller in owner group 2000 (perm=0) + supp group 2002 (perm=6 & mask=4 -> 4): union allows read, denies write!
    assert_eq!(perm::posix_acl_check(1002, 2000, &[2002], 1000, 2000, &acl, vfs::MAY_READ), Ok(true));
    assert_eq!(perm::posix_acl_check(1002, 2000, &[2002], 1000, 2000, &acl, vfs::MAY_WRITE), Ok(false));
    // Group member does NOT fall through to OTHER (which is rwx).
    assert_eq!(perm::posix_acl_check(1003, 2000, &[], 1000, 2000, &acl, vfs::MAY_READ), Ok(false));
    // Unmatched user hits ACL_OTHER.
    assert_eq!(perm::posix_acl_check(1004, 3000, &[], 1000, 2000, &acl, vfs::MAY_WRITE), Ok(true));
}

#[test]
fn test_posix_acl_from_default_inheritance() {
    let def_with_mask = encode_acl_v2(perm::POSIX_ACL_XATTR_VERSION, &[
        (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_USER, 6, 1001),
        (perm::ACL_GROUP_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_MASK, 6, perm::ACL_UNDEFINED_ID),
        (perm::ACL_OTHER, 4, perm::ACL_UNDEFINED_ID),
    ]);
    let (child_bytes, new_mode) = perm::posix_acl_from_default(&def_with_mask, vfs::S_IFREG | 0o640).unwrap();
    assert_eq!(new_mode, vfs::S_IFREG | 0o640);
    let child_acl = perm::parse_posix_acl(&child_bytes).unwrap();
    assert_eq!(child_acl.user_obj, 6);
    assert_eq!(child_acl.group_obj, 7); // preserved, mask carries group class!
    assert_eq!(child_acl.mask, Some(4));
    assert_eq!(child_acl.other, 0);

    let def_no_mask = encode_acl_v2(perm::POSIX_ACL_XATTR_VERSION, &[
        (perm::ACL_USER_OBJ, 7, perm::ACL_UNDEFINED_ID),
        (perm::ACL_GROUP_OBJ, 5, perm::ACL_UNDEFINED_ID),
        (perm::ACL_OTHER, 5, perm::ACL_UNDEFINED_ID),
    ]);
    let (dir_bytes, dir_mode) = perm::posix_acl_from_default(&def_no_mask, vfs::S_IFDIR | 0o770).unwrap();
    assert_eq!(dir_mode, vfs::S_IFDIR | 0o750);
    let dir_acl = perm::parse_posix_acl(&dir_bytes).unwrap();
    assert_eq!((dir_acl.user_obj, dir_acl.group_obj, dir_acl.mask, dir_acl.other), (7, 5, None, 0));
}

fn base_cred(uid: u32) -> perm::Cred {
    perm::Cred {
        uid,
        euid: uid,
        suid: uid,
        fsuid: uid,
        gid: uid,
        egid: uid,
        sgid: uid,
        fsgid: uid,
        ngroups: 0,
        groups: [0u32; perm::NGROUPS_MAX],
        cap_eff: if uid == 0 { perm::CAP_FULL } else { 0 },
        cap_prm: if uid == 0 { perm::CAP_FULL } else { 0 },
        cap_inh: 0,
        cap_bnd: perm::CAP_FULL,
        userns: 0,
    }
}

#[test]
fn test_securebits_xattr_and_ptrace_may_access() {
    assert!(perm::set_securebits(0, perm::SECBIT_KEEP_CAPS, false).is_err());
    let sb = perm::set_securebits(0, perm::SECBIT_KEEP_CAPS | perm::SECBIT_KEEP_CAPS_LOCKED, true).unwrap();
    assert_eq!(sb, perm::SECBIT_KEEP_CAPS | perm::SECBIT_KEEP_CAPS_LOCKED);
    assert!(perm::set_securebits(sb, perm::SECBIT_KEEP_CAPS_LOCKED, true).is_err());
    assert!(perm::set_securebits(sb, perm::SECBIT_KEEP_CAPS, true).is_err());
    assert!(perm::set_securebits(0, 1u32 << 20, true).is_err());

    let root = base_cred(0);
    let mut unpriv = base_cred(1000);
    let mut drop_cred = root;
    drop_cred.uid = 1000;
    drop_cred.euid = 1000;
    drop_cred.suid = 1000;
    drop_cred.fsuid = 1000;
    perm::fix_caps_with_secbits(&root, &mut drop_cred, perm::SECBIT_NO_SETUID_FIXUP, false);
    assert_eq!(drop_cred.cap_eff, perm::CAP_FULL);

    assert!(perm::check_security_xattr_perm(&unpriv, b"user.test", true).is_ok());
    assert!(perm::check_security_xattr_perm(&unpriv, b"security.capability", false).is_ok());
    assert!(perm::check_security_xattr_perm(&unpriv, b"security.capability", true).is_err());
    unpriv.cap_eff = 1u64 << perm::CAP_SYS_ADMIN;
    unpriv.cap_prm = 1u64 << perm::CAP_SYS_ADMIN;
    assert!(perm::check_security_xattr_perm(&unpriv, b"security.selinux", true).is_ok());
    assert!(perm::check_security_xattr_perm(&unpriv, b"security.capability", true).is_err());
    unpriv.cap_eff |= 1u64 << perm::CAP_SETFCAP;
    unpriv.cap_prm |= 1u64 << perm::CAP_SETFCAP;
    assert!(perm::check_security_xattr_perm(&unpriv, b"security.capability", true).is_ok());

    let c1 = base_cred(1000);
    let mut c2 = base_cred(1000);
    assert_eq!(perm::ptrace_may_access_cred(&c1, &c2, perm::PTRACE_MODE_ATTACH, perm::SUID_DUMP_USER), Ok(()));
    assert!(perm::ptrace_may_access_cred(&c1, &c2, perm::PTRACE_MODE_ATTACH, perm::SUID_DUMP_DISABLE).is_err());
    c2.cap_prm = 1u64 << perm::CAP_NET_RAW;
    assert!(perm::ptrace_may_access_cred(&c1, &c2, perm::PTRACE_MODE_ATTACH, perm::SUID_DUMP_USER).is_err());
    let mut c1_cap = c1;
    c1_cap.cap_prm = 1u64 << perm::CAP_NET_RAW;
    assert_eq!(perm::ptrace_may_access_cred(&c1_cap, &c2, perm::PTRACE_MODE_ATTACH, perm::SUID_DUMP_USER), Ok(()));
    assert!(perm::ptrace_may_access_cred(&c1_cap, &c2, perm::PTRACE_MODE_ATTACH | perm::PTRACE_MODE_FSCREDS, perm::SUID_DUMP_USER).is_err());
    assert_eq!(perm::ptrace_may_access_cred(&root, &c2, perm::PTRACE_MODE_ATTACH, perm::SUID_DUMP_DISABLE), Ok(()));
}

#[test]
fn test_filecaps_parse_and_exec_transform() {
    let mut raw_v2 = alloc::vec::Vec::new();
    raw_v2.extend_from_slice(&(perm::VFS_CAP_REVISION_2 | perm::VFS_CAP_FLAGS_EFFECTIVE).to_le_bytes());
    raw_v2.extend_from_slice(&(1u32 << perm::CAP_NET_RAW).to_le_bytes());
    raw_v2.extend_from_slice(&0u32.to_le_bytes());
    raw_v2.extend_from_slice(&(1u32 << (perm::CAP_BPF - 32)).to_le_bytes());
    raw_v2.extend_from_slice(&0u32.to_le_bytes());

    let fc = perm::parse_vfs_cap_data(&raw_v2).unwrap();
    assert_eq!(fc.revision, 2);
    assert!(fc.effective);
    assert_eq!(fc.permitted, (1u64 << perm::CAP_NET_RAW) | (1u64 << perm::CAP_BPF));

    let mut raw_v3 = raw_v2.clone();
    raw_v3[3] = 0x03;
    raw_v3.extend_from_slice(&1000u32.to_le_bytes());
    let fc3 = perm::parse_vfs_cap_data(&raw_v3).unwrap();
    assert_eq!((fc3.revision, fc3.rootid), (3, 1000));
    assert!(perm::parse_vfs_cap_data(&raw_v2[..10]).is_err());

    let old = base_cred(1000);
    let mut new = old;
    let out = perm::apply_filecaps_exec_cred(
        &old, &mut new, 0, perm::SECBIT_KEEP_CAPS, false, false, false, Some(fc),
    ).unwrap();
    assert_eq!(new.cap_prm, (1u64 << perm::CAP_NET_RAW) | (1u64 << perm::CAP_BPF));
    assert_eq!(new.cap_eff, new.cap_prm);
    assert_eq!(out.new_secbits & perm::SECBIT_KEEP_CAPS, 0);
    assert!(out.secure_exec);
    assert!(out.audit_fcaps);

    let mut nnp_new = old;
    perm::apply_filecaps_exec_cred(
        &old, &mut nnp_new, 0, 0, true, false, false, Some(fc),
    ).unwrap();
    assert_eq!(nnp_new.cap_prm, 0);
    assert_eq!(nnp_new.cap_eff, 0);

    let mut bnd_old = old;
    bnd_old.cap_bnd &= !(1u64 << perm::CAP_NET_RAW);
    let mut bnd_new = bnd_old;
    assert!(perm::apply_filecaps_exec_cred(
        &bnd_old, &mut bnd_new, 0, 0, false, false, false, Some(fc),
    ).is_err());

    let mut ns_new = old;
    perm::apply_filecaps_exec_cred(
        &old, &mut ns_new, 0, 0, false, false, false, Some(fc3),
    ).unwrap();
    assert_eq!(ns_new.cap_prm, 0);
}

#[test]
fn test_audit_seccomp_notif_landlock_and_keyquota() {
    let mut ring = perm::AuditRing::new();
    for i in 0..140u32 {
        ring.push(perm::AUDIT_SECCOMP, 10 + i, 1000, i, -1, 0x7fc0_0000, 0);
    }
    assert_eq!(ring.len, perm::AUDIT_RING_CAPACITY);
    assert_eq!(ring.dropped, 12);
    let recent = ring.read_recent(3);
    assert_eq!(recent.len(), 3);
    assert_eq!((recent[0].pid, recent[1].pid, recent[2].pid), (147, 148, 149));
    ring.clear();
    assert_eq!(ring.len, 0);

    let sizes = seccomp::get_notif_sizes();
    assert_eq!((sizes.seccomp_notif, sizes.seccomp_notif_resp, sizes.seccomp_data), (80, 24, 64));
    assert_eq!(seccomp::encode_notif_sizes_bytes(&sizes), [80, 0, 24, 0, 64, 0]);
    assert!(seccomp::is_known_action(seccomp::SECCOMP_RET_USER_NOTIF));
    assert!(seccomp::is_known_action(seccomp::SECCOMP_RET_TRACE));
    assert!(!seccomp::is_known_action(0x1234_0000));
    assert!(seccomp::validate_filter_flags(seccomp::SECCOMP_FILTER_FLAG_NEW_LISTENER | seccomp::SECCOMP_FILTER_FLAG_LOG).is_ok());
    assert!(seccomp::validate_filter_flags(seccomp::SECCOMP_FILTER_FLAG_NEW_LISTENER | seccomp::SECCOMP_FILTER_FLAG_TSYNC).is_err());
    assert!(seccomp::validate_filter_flags(seccomp::SECCOMP_FILTER_FLAG_TSYNC_ESRCH).is_err());

    let good_resp = seccomp::SeccompNotifResp { id: 7, val: 0, error: 0, flags: seccomp::SECCOMP_USER_NOTIF_FLAG_CONTINUE };
    assert!(seccomp::validate_notif_resp(&good_resp).is_ok());
    let bad_resp = seccomp::SeccompNotifResp { id: 7, val: 1, error: 0, flags: seccomp::SECCOMP_USER_NOTIF_FLAG_CONTINUE };
    assert!(seccomp::validate_notif_resp(&bad_resp).is_err());

    let notif = seccomp::SeccompNotif {
        id: 42,
        pid: 123,
        flags: 0,
        data: seccomp::SeccompData {
            nr: 221,
            arch: seccomp::AUDIT_ARCH_AARCH64,
            instruction_pointer: 0x4000_1000,
            args: [1, 2, 3, 4, 5, 6],
        },
    };
    let enc = seccomp::encode_notif_bytes(&notif);
    assert_eq!(u64::from_le_bytes(enc[0..8].try_into().unwrap()), 42);
    assert_eq!(u32::from_le_bytes(enc[8..12].try_into().unwrap()), 123);

    assert_eq!(landlock::LANDLOCK_ABI_VERSION, 12);
    assert!(landlock::validate_ruleset_masks(
        landlock::LANDLOCK_ACCESS_FS_RESOLVE_UNIX,
        landlock::LANDLOCK_ACCESS_NET_BIND_UDP | landlock::LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP,
        0,
    ).is_ok());
    assert!(landlock::is_domain_prefix(&[1, 2], &[1, 2, 3]));
    assert!(!landlock::is_domain_prefix(&[1, 3], &[1, 2, 3]));
    assert!(landlock::is_safe_device_ioctl(0x5451));
    assert!(!landlock::is_safe_device_ioctl(0x5401));

    assert_eq!(keys::release_quota_charge(5, 100, 40), (4, 60));
    assert_eq!(keys::delta_quota_charge(100, 40, 80, keys::KEYQUOTA_MAX_BYTES), Ok(140));
    assert!(keys::delta_quota_charge(100, 0, keys::KEYQUOTA_MAX_BYTES, keys::KEYQUOTA_MAX_BYTES).is_err());
}

#[test]
fn test_vr3_landlock_stacking_and_normalization() {
    use landlock::{
        ioctl_required_access, normalize_abs_bytes, rename_access_masks, udp_access_mask,
        validate_restrict_self, Landlock, LandlockLayer, LANDLOCK_ACCESS_FS_EXECUTE,
        LANDLOCK_ACCESS_FS_IOCTL_DEV, LANDLOCK_ACCESS_FS_MAKE_DIR, LANDLOCK_ACCESS_FS_MAKE_REG,
        LANDLOCK_ACCESS_FS_READ_FILE, LANDLOCK_ACCESS_FS_REMOVE_FILE, LANDLOCK_ACCESS_FS_WRITE_FILE,
        LANDLOCK_ACCESS_NET_BIND_TCP, LANDLOCK_ACCESS_NET_BIND_UDP, LANDLOCK_ACCESS_NET_CONNECT_TCP,
        LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP, LANDLOCK_RESTRICT_SELF_TSYNC,
        LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET, LANDLOCK_SCOPE_SIGNAL,
    };

    assert_eq!(normalize_abs_bytes(b"/sandbox/../etc/passwd"), b"/etc/passwd");
    assert_eq!(normalize_abs_bytes(b"/sandbox/./sub/../file"), b"/sandbox/file");
    assert_eq!(normalize_abs_bytes(b"/../..///"), b"/");

    let mut ll = Landlock::new();
    assert!(ll.check_access(b"/etc/passwd", LANDLOCK_ACCESS_FS_READ_FILE).is_ok());
    assert!(ll.check_mount().is_ok());

    let layer1 = LandlockLayer {
        domain_id: 1,
        handled_fs: LANDLOCK_ACCESS_FS_READ_FILE
            | LANDLOCK_ACCESS_FS_WRITE_FILE
            | LANDLOCK_ACCESS_FS_MAKE_REG
            | LANDLOCK_ACCESS_FS_REMOVE_FILE
            | LANDLOCK_ACCESS_FS_IOCTL_DEV,
        handled_net: LANDLOCK_ACCESS_NET_BIND_TCP
            | LANDLOCK_ACCESS_NET_CONNECT_TCP
            | LANDLOCK_ACCESS_NET_BIND_UDP,
        scoped: LANDLOCK_SCOPE_SIGNAL | LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET,
        quiet_fs: 0,
        quiet_net: 0,
        quiet_scoped: 0,
        handled_permissions: 0,
        allowed_ns_types: 0,
        quiet_ns_types: 0,
        allowed_caps: 0,
        quiet_caps: 0,
        path_rules: vec![(
            normalize_abs_bytes(b"/sandbox"),
            LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE,
        )],
        net_rules: vec![
            (443, LANDLOCK_ACCESS_NET_CONNECT_TCP),
            (5353, LANDLOCK_ACCESS_NET_BIND_UDP),
        ],
    };
    assert!(ll.restrict(layer1).is_ok());

    assert!(ll.check_access(b"/sandbox/data", LANDLOCK_ACCESS_FS_READ_FILE).is_ok());
    assert!(ll.check_access(b"/sandbox/../etc/passwd", LANDLOCK_ACCESS_FS_READ_FILE).is_err());
    assert!(ll.check_access(b"/sandbox/data", LANDLOCK_ACCESS_FS_MAKE_REG).is_err());
    assert_eq!(ll.first_denying_fs_domain(b"/etc/passwd", LANDLOCK_ACCESS_FS_READ_FILE), 1);

    // Layer 2 grants "/" READ|WRITE and port 80 + 443 BIND|CONNECT; monotonicity ensures
    // Layer 1 denials cannot be undone and Layer 2 extra restrictions apply.
    let layer2 = LandlockLayer {
        domain_id: 2,
        handled_fs: LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_READ_FILE,
        handled_net: LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP,
        scoped: 0,
        quiet_fs: 0,
        quiet_net: 0,
        quiet_scoped: 0,
        handled_permissions: 0,
        allowed_ns_types: 0,
        quiet_ns_types: 0,
        allowed_caps: 0,
        quiet_caps: 0,
        path_rules: vec![
            (normalize_abs_bytes(b"/"), LANDLOCK_ACCESS_FS_READ_FILE),
            (normalize_abs_bytes(b"/readonly"), LANDLOCK_ACCESS_FS_READ_FILE),
        ],
        net_rules: vec![
            (80, LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP),
            (443, LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP),
        ],
    };
    assert!(ll.restrict(layer2).is_ok());

    assert!(ll.check_access(b"/etc/passwd", LANDLOCK_ACCESS_FS_READ_FILE).is_err());
    assert!(ll.check_access(b"/sandbox/data", LANDLOCK_ACCESS_FS_READ_FILE).is_ok());
    assert!(ll.check_access(b"/sandbox/data", LANDLOCK_ACCESS_FS_WRITE_FILE).is_err());
    assert_eq!(ll.first_denying_fs_domain(b"/sandbox/data", LANDLOCK_ACCESS_FS_WRITE_FILE), 2);
    assert!(ll.check_access(b"/sandbox/x", LANDLOCK_ACCESS_FS_EXECUTE).is_ok());

    assert!(ll.check_net(443, LANDLOCK_ACCESS_NET_CONNECT_TCP).is_ok());
    assert!(ll.check_net(443, LANDLOCK_ACCESS_NET_BIND_TCP).is_err());
    assert!(ll.check_net(80, LANDLOCK_ACCESS_NET_CONNECT_TCP).is_err());
    assert!(ll.check_net(5353, udp_access_mask(true)).is_ok());
    assert_eq!(udp_access_mask(false), LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP);

    assert!(ll.check_mount().is_err());
    assert_eq!(ll.first_denying_mount_layer().unwrap().0, 1);
    assert!(ll.check_scope(LANDLOCK_SCOPE_SIGNAL, &[1]).is_ok());
    assert!(ll.check_scope(LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET, &[2]).is_err());
    assert_eq!(ll.first_denying_scope_domain(LANDLOCK_SCOPE_SIGNAL, &[2]), 1);
    assert!(ll.check_ptrace(&[1, 2, 9]).is_ok());
    assert!(ll.check_ptrace(&[1]).is_err());

    assert_eq!(ioctl_required_access(false, 0x5401), None);
    assert_eq!(ioctl_required_access(true, 0x5451), None);
    assert_eq!(ioctl_required_access(true, 0x5401), Some(LANDLOCK_ACCESS_FS_IOCTL_DEV));
    let (diff_dir, rm, mk, dst_rm) = rename_access_masks(0o040755, Some(0o100644), false);
    assert!(diff_dir);
    assert_eq!(mk, LANDLOCK_ACCESS_FS_MAKE_DIR);
    assert!(rm != 0 && dst_rm == Some(LANDLOCK_ACCESS_FS_REMOVE_FILE));
    assert_eq!(validate_restrict_self(-1, 0, true, false), Err(vfs::errno::EBADF));
    assert_eq!(validate_restrict_self(-1, LANDLOCK_RESTRICT_SELF_TSYNC, false, false), Ok(true));
    assert!(validate_restrict_self(3, 0, false, false).is_err());
    assert_eq!(validate_restrict_self(3, 0, true, false), Ok(false));
}

#[test]
fn test_vr3_seccomp_stacking_monotonicity() {
    use seccomp::{
        decode_sock_filters, decode_sock_fprog, encode_seccomp_data, eval_filter,
        seccomp_errno_from_ret, seccomp_trace_msg_from_ret, validate_notif_set_flags, Seccomp,
        SockFilter, AUDIT_ARCH_AARCH64, SECCOMP_RET_ALLOW, SECCOMP_RET_ERRNO,
        SECCOMP_RET_KILL_PROCESS, SECCOMP_RET_LOG, SECCOMP_RET_TRACE, SECCOMP_RET_USER_NOTIF,
        SECCOMP_USER_NOTIF_FD_SYNC_WAKE_UP,
    };

    let ret_allow = SockFilter { code: 0x06, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW };
    assert!(Seccomp::new().apply_filter(0, vec![ret_allow], false, false).is_err());

    let mut strict = Seccomp::new();
    assert!(strict.set_strict().is_ok());
    assert!(strict.set_strict().is_err());
    assert!(strict.apply_filter(0, vec![ret_allow], true, false).is_err());
    assert!(Seccomp::eval_strict_syscall(63));
    assert!(Seccomp::eval_strict_syscall(64));
    assert!(Seccomp::eval_strict_syscall(93));
    assert!(Seccomp::eval_strict_syscall(139));
    assert!(!Seccomp::eval_strict_syscall(221));

    // Filter 1: nr==39 -> TRACE|0x11, nr==202 -> ERRNO|1, else ALLOW
    let f1 = vec![
        SockFilter { code: 0x20, jt: 0, jf: 0, k: 0 },
        SockFilter { code: 0x15, jt: 2, jf: 0, k: 39 },
        SockFilter { code: 0x15, jt: 2, jf: 0, k: 202 },
        ret_allow,
        SockFilter { code: 0x06, jt: 0, jf: 0, k: SECCOMP_RET_TRACE | 0x11 },
        SockFilter { code: 0x06, jt: 0, jf: 0, k: SECCOMP_RET_ERRNO | 1 },
    ];
    // Filter 2: nr==39 -> ALLOW (weaker than TRACE!), nr==202 -> LOG, nr==257 -> USER_NOTIF, nr==57 -> KILL_PROCESS
    let f2 = vec![
        SockFilter { code: 0x20, jt: 0, jf: 0, k: 0 },
        SockFilter { code: 0x15, jt: 3, jf: 0, k: 39 },
        SockFilter { code: 0x15, jt: 3, jf: 0, k: 202 },
        SockFilter { code: 0x15, jt: 3, jf: 0, k: 257 },
        SockFilter { code: 0x15, jt: 3, jf: 0, k: 57 },
        ret_allow,
        SockFilter { code: 0x06, jt: 0, jf: 0, k: SECCOMP_RET_LOG },
        SockFilter { code: 0x06, jt: 0, jf: 0, k: SECCOMP_RET_USER_NOTIF },
        SockFilter { code: 0x06, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },
    ];

    let mut sc = Seccomp::new();
    assert!(sc.apply_filter(0, f1, true, false).is_ok());
    assert!(sc.apply_filter(0, f2, true, false).is_ok());

    let eval_stack = |nr: i32| -> (u32, usize) {
        let data = encode_seccomp_data(nr, AUDIT_ARCH_AARCH64, 0x1000, [1, 2, 3, 4, 5, 6]);
        let acts: Vec<u32> = sc.filters.iter().rev().map(|f| eval_filter(f, &data)).collect();
        Seccomp::select_action(&acts)
    };

    let (a39, idx39) = eval_stack(39);
    assert_eq!((a39, idx39), (SECCOMP_RET_TRACE | 0x11, 1));
    assert_eq!(seccomp_trace_msg_from_ret(a39), 0x11);

    let (a202, idx202) = eval_stack(202);
    assert_eq!((a202, idx202), (SECCOMP_RET_ERRNO | 1, 1));
    assert_eq!(seccomp_errno_from_ret(a202), 1);

    let (a257, idx257) = eval_stack(257);
    assert_eq!((a257, idx257), (SECCOMP_RET_USER_NOTIF, 0));

    let (a57, idx57) = eval_stack(57);
    assert_eq!((a57, idx57), (SECCOMP_RET_KILL_PROCESS, 0));

    let (a1, _) = eval_stack(1);
    assert_eq!(a1, SECCOMP_RET_ALLOW);

    let mut raw_fprog = [0u8; 16];
    raw_fprog[0..2].copy_from_slice(&1u16.to_le_bytes());
    raw_fprog[8..16].copy_from_slice(&0xdead_beefu64.to_le_bytes());
    assert_eq!(decode_sock_fprog(&raw_fprog), (1, 0xdead_beef));
    let mut raw_ins = [0u8; 8];
    raw_ins[0..2].copy_from_slice(&0x06u16.to_le_bytes());
    raw_ins[4..8].copy_from_slice(&SECCOMP_RET_ALLOW.to_le_bytes());
    let dec = decode_sock_filters(&raw_ins, 1);
    assert_eq!((dec.len(), dec[0].code, dec[0].k), (1, 0x06, SECCOMP_RET_ALLOW));
    assert!(validate_notif_set_flags(SECCOMP_USER_NOTIF_FD_SYNC_WAKE_UP as u64).is_ok());
    assert!(validate_notif_set_flags(0x10).is_err());
}

#[test]
fn test_vr3_perm_exec_caps_and_inode_permission() {
    let mut raw_v2 = vec![0u8; perm::XATTR_CAPS_SZ_2];
    let magic = perm::VFS_CAP_REVISION_2 | perm::VFS_CAP_FLAGS_EFFECTIVE;
    raw_v2[0..4].copy_from_slice(&magic.to_le_bytes());
    raw_v2[4..8].copy_from_slice(&((1u32 << perm::CAP_NET_BIND_SERVICE) | (1u32 << perm::CAP_NET_RAW)).to_le_bytes());
    let fc = perm::parse_vfs_cap_data(&raw_v2).unwrap();

    let mut prev = perm::Cred::root();
    prev.uid = 1000;
    prev.euid = 1000;
    prev.suid = 1000;
    prev.fsuid = 1000;
    prev.gid = 1000;
    prev.egid = 1000;
    prev.sgid = 1000;
    prev.fsgid = 1000;
    prev.cap_eff = 1u64 << perm::CAP_SETUID;
    prev.cap_prm = 1u64 << perm::CAP_SETUID;
    prev.cap_inh = 1u64 << perm::CAP_NET_BIND_SERVICE;
    prev.cap_bnd &= !(1u64 << perm::CAP_SYS_ADMIN);

    let mut new = prev;
    new.exec_suid_sgid(0, 0, vfs::S_IFREG | vfs::S_ISUID | 0o755, false, false, true, true);
    assert_eq!(new.euid, 0);
    let out = prev.exec_caps(&mut new, 0, perm::SECBIT_KEEP_CAPS, false, false, false, Some(fc)).unwrap();
    assert_eq!(new.cap_prm, (1u64 << perm::CAP_NET_BIND_SERVICE) | (1u64 << perm::CAP_NET_RAW));
    assert_eq!(new.cap_bnd, prev.cap_bnd);
    assert_eq!(new.cap_inh, prev.cap_inh);
    assert_eq!(out.new_secbits & perm::SECBIT_KEEP_CAPS, 0);

    // Unsafe ptrace without CAP_SETUID clamps permitted/effective to prev.cap_prm and drops suid.
    let mut pt_new = prev;
    pt_new.exec_suid_sgid(0, 0, vfs::S_IFREG | vfs::S_ISUID | 0o755, false, false, true, true);
    let mut pt_cred = prev;
    pt_cred.cap_eff = 0;
    pt_cred.exec_caps(&mut pt_new, 0, 0, false, true, false, Some(fc)).unwrap();
    assert_eq!(pt_new.euid, 1000);
    assert_eq!(pt_new.cap_prm, 0);
    assert_eq!(pt_new.cap_eff, 0);

    // SECBIT_NOROOT drops root caps when no filecaps are present.
    let root = perm::Cred::root();
    let mut noroot_new = root;
    root.exec_caps(&mut noroot_new, 0, perm::SECBIT_NOROOT, false, false, false, None).unwrap();
    assert_eq!((noroot_new.cap_prm, noroot_new.cap_eff), (0, 0));

    // inode_permission: ROFS / immutable / append-only / DAC
    let attr = vfs::Attr { mode: vfs::S_IFREG | 0o644, uid: 1000, gid: 1000, ..Default::default() };
    assert_eq!(perm::inode_permission(&prev, &attr, vfs::MAY_WRITE, 1000, true, true, 0, false), Err(vfs::errno::EROFS));
    assert_eq!(perm::inode_permission(&prev, &attr, vfs::MAY_WRITE, 1000, true, false, perm::FS_IMMUTABLE_FL, false), Err(vfs::errno::EPERM));
    assert_eq!(perm::inode_permission(&prev, &attr, vfs::MAY_WRITE, 1000, true, false, perm::FS_APPEND_FL, false), Err(vfs::errno::EPERM));
    assert!(perm::inode_permission(&prev, &attr, vfs::MAY_WRITE, 1000, true, false, perm::FS_APPEND_FL, true).is_ok());

    let mut fsc = prev;
    fsc.apply_setfsuid(1000, 1000, 1000, 1000, 1000, 1000, 0, false, false);
    assert_eq!(fsc.fsuid, 1000);
    fsc.apply_setfsgid(2000, false);
    assert_eq!(fsc.fsgid, 1000);
    fsc.apply_setfsgid(2000, true);
    assert_eq!(fsc.fsgid, 2000);
}

#[test]
fn test_vr3_keys_check_perm_logon_possession_and_quota() {
    assert_eq!(keys::Key::parse_kind(b".dot"), Err(vfs::errno::EPERM));
    assert!(matches!(keys::Key::parse_kind(b"logon"), Ok(keys::KeyKind::Logon)));
    assert_eq!(keys::Key::parse_kind(b"bad"), Err(vfs::errno::ENODEV));

    // UID / GID / Other separation + zero perm denial + possession monotonicity
    let user_key = keys::Key {
        kind: keys::KeyKind::User,
        uid: 1000,
        gid: 2000,
        perm: keys::KEY_POS_READ | keys::KEY_POS_SEARCH | keys::KEY_USR_VIEW | keys::KEY_GRP_READ | keys::KEY_OTH_SEARCH,
        flags: keys::KEY_FLAG_INSTANTIATED,
        expiry: 100,
    };
    assert!(user_key.check_perm(1000, 9999, false, keys::KEY_NEED_VIEW, 50).is_ok());
    assert_eq!(user_key.check_perm(1000, 9999, false, keys::KEY_NEED_READ, 50), Err(vfs::errno::EACCES));
    assert!(user_key.check_perm(1000, 9999, true, keys::KEY_NEED_READ, 50).is_ok());
    assert!(user_key.check_perm(1001, 2000, false, keys::KEY_NEED_READ, 50).is_ok());
    assert_eq!(user_key.check_perm(1001, 9999, false, keys::KEY_NEED_READ, 50), Err(vfs::errno::EACCES));
    assert!(user_key.check_perm(1001, 9999, false, keys::KEY_NEED_SEARCH, 50).is_ok());
    assert_eq!(user_key.check_perm(1000, 2000, true, keys::KEY_NEED_READ, 100), Err(keys::EKEYEXPIRED));

    // Zero perm denies all callers even if possessed & UID matches
    let zero_key = keys::Key { perm: 0, ..user_key };
    assert_eq!(zero_key.check_perm(1000, 2000, true, keys::KEY_NEED_VIEW, 50), Err(vfs::errno::EACCES));

    // Possessed + KEY_POS_SEARCH implies KEY_NEED_READ for user keys
    let pos_search_only = keys::Key { perm: keys::KEY_POS_SEARCH, ..user_key };
    assert!(pos_search_only.check_perm(9999, 9999, true, keys::KEY_NEED_READ, 50).is_ok());

    // Logon keys deny KEY_NEED_READ with EOPNOTSUPP even for possessed owner, while allowing VIEW/SEARCH/WRITE
    let logon_key = keys::Key {
        kind: keys::KeyKind::Logon,
        perm: keys::KEY_POS_ALL | keys::KEY_USR_ALL,
        ..user_key
    };
    assert_eq!(logon_key.check_perm(1000, 2000, true, keys::KEY_NEED_READ, 50), Err(vfs::errno::EOPNOTSUPP));
    assert!(logon_key.check_perm(1000, 2000, true, keys::KEY_NEED_VIEW, 50).is_ok());
    assert!(logon_key.check_perm(1000, 2000, true, keys::KEY_NEED_SEARCH, 50).is_ok());

    // Revoked / negative / quota bounds
    let rev_key = keys::Key { flags: keys::KEY_FLAG_REVOKED, ..logon_key };
    assert_eq!(rev_key.check_perm(1000, 2000, true, keys::KEY_NEED_VIEW, 500), Err(vfs::errno::EKEYREVOKED));
    let neg_key = keys::Key { flags: keys::KEY_FLAG_NEGATIVE, ..user_key };
    assert_eq!(neg_key.check_perm(1000, 2000, true, keys::KEY_NEED_READ, 50), Err(vfs::errno::ENOKEY));
    assert_eq!(keys::check_chown_access(1000), Err(vfs::errno::EACCES));
    assert_eq!(keys::check_get_persistent_access(1001, 1000), Err(vfs::errno::EPERM));
    assert!(keys::check_quota_charge(keys::KEYQUOTA_MAX_KEYS, 0, 0, keys::KEYQUOTA_MAX_KEYS, keys::KEYQUOTA_MAX_BYTES).is_err());
    assert_eq!(keys::check_quota_charge(1, 100, 50, keys::KEYQUOTA_MAX_KEYS, keys::KEYQUOTA_MAX_BYTES), Ok((2, 150)));
}

#[test]
fn test_crypto_kat_hashes_and_ciphers() {
    let (passed, failed) = crypto::run_kat_selftests();
    assert_eq!(failed, 0);
    assert!(passed >= 13);

    // FIPS 202 SHA3 empty string vectors
    let s3_224 = crypto::sha3_hash(28, b"").unwrap();
    assert_eq!(&s3_224[..4], &[0x6b, 0x4e, 0x03, 0x42]);
    let s3_384 = crypto::sha3_hash(48, b"").unwrap();
    assert_eq!(&s3_384[..4], &[0x0c, 0x63, 0xa7, 0x5b]);
    let s3_512 = crypto::sha3_hash(64, b"").unwrap();
    assert_eq!(&s3_512[..4], &[0xa6, 0x9f, 0x73, 0xcc]);

    // AES-256-GCM encrypt/decrypt + tampered tag detection
    let k32 = [0x42u8; 32];
    let iv12 = [0x11u8; 12];
    let aad = b"header-aad";
    let pt = b"secret payload 1234567890!";
    let mut ct = crypto::aes_gcm_crypt(&k32, &iv12, aad, pt, 16, true).unwrap();
    assert_eq!(crypto::aes_gcm_crypt(&k32, &iv12, aad, &ct, 16, false).unwrap(), pt);
    let last = ct.len() - 1;
    ct[last] ^= 1;
    assert_eq!(crypto::aes_gcm_crypt(&k32, &iv12, aad, &ct, 16, false), Err(crypto::EBADMSG_CODE));

    // AES-128-CCM tampered tag detection
    let iv16 = [0x01u8; 16];
    let mut ccm = crypto::aes_ccm_crypt(&k32[..16], &iv16, aad, pt, 8, true).unwrap();
    assert_eq!(crypto::aes_ccm_crypt(&k32[..16], &iv16, aad, &ccm, 8, false).unwrap(), pt);
    let clast = ccm.len() - 1;
    ccm[clast] ^= 0x80;
    assert_eq!(crypto::aes_ccm_crypt(&k32[..16], &iv16, aad, &ccm, 8, false), Err(crypto::EBADMSG_CODE));

    // RFC 8439 Sec 2.8.2 ChaCha20-Poly1305 vector
    let rfc_k: [u8; 32] = [
        0x80,0x81,0x82,0x83,0x84,0x85,0x86,0x87,0x88,0x89,0x8a,0x8b,0x8c,0x8d,0x8e,0x8f,
        0x90,0x91,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0x9b,0x9c,0x9d,0x9e,0x9f,
    ];
    let rfc_iv: [u8; 12] = [0x07,0x00,0x00,0x00, 0x40,0x41,0x42,0x43, 0x44,0x45,0x46,0x47];
    let rfc_aad: [u8; 12] = [0x50,0x51,0x52,0x53, 0xc0,0xc1,0xc2,0xc3, 0xc4,0xc5,0xc6,0xc7];
    let rfc_pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let rfc_out = crypto::chacha20poly1305_crypt(&rfc_k, &rfc_iv, &rfc_aad, rfc_pt, true).unwrap();
    let exp_tag: [u8; 16] = [
        0x1a,0xe1,0x0b,0x59,0x4f,0x09,0xe2,0x6a,0x7e,0x90,0x2e,0xcb,0xd0,0x60,0x06,0x91,
    ];
    assert_eq!(&rfc_out[rfc_pt.len()..], &exp_tag);
    assert_eq!(crypto::chacha20poly1305_crypt(&rfc_k, &rfc_iv, &rfc_aad, &rfc_out, false).unwrap(), rfc_pt);
}

#[test]
fn test_crypto_af_alg_validation_authenc_and_netlink_zero_leak() {
    // Reject recursive templates (LTP af_alg01)
    assert_eq!(crypto::validate_alg_name_bytes(b"hash", b"hmac(hmac(sha256))"), Err(vfs::errno::EINVAL));
    assert_eq!(crypto::validate_alg_name_bytes(b"skcipher", b"cbc(cbc(aes))"), Err(vfs::errno::EINVAL));
    assert!(crypto::validate_alg_name_bytes(b"hash", b"hmac(sha256)").is_ok());
    assert!(crypto::validate_alg_name_bytes(b"aead", b"rfc7539(chacha20,poly1305)").is_ok());

    // Malformed authenc key (LTP af_alg06)
    let bad_key = [9u8, 0, 1, 0, 0, 0, 0, 0, 0];
    assert_eq!(crypto::parse_authenc_key(&bad_key), Err(vfs::errno::EINVAL));

    // Valid authenc key (LTP af_alg08 layout: rta_len=8, rta_type=1, enckeylen_be=16)
    let mut good_key = vec![8u8, 0, 1, 0, 0, 0, 0, 16];
    good_key.extend_from_slice(&[0x11u8; 16]); // authkey
    good_key.extend_from_slice(&[0x22u8; 16]); // enckey
    let (ak, ek) = crypto::parse_authenc_key(&good_key).unwrap();
    let iv = [0x33u8; 16];
    let pt = [0x44u8; 16];
    let mut ct = crypto::authenc_hmac_sha256_cbc_aes(&ak, &ek, &iv, b"aad12345", &pt, 16, true).unwrap();
    assert_eq!(crypto::authenc_hmac_sha256_cbc_aes(&ak, &ek, &iv, b"aad12345", &ct, 16, false).unwrap(), pt);
    let clast = ct.len() - 1;
    ct[clast] ^= 0xff;
    assert_eq!(crypto::authenc_hmac_sha256_cbc_aes(&ak, &ek, &iv, b"aad12345", &ct, 16, false), Err(crypto::EBADMSG_CODE));

    // NETLINK_CRYPTO zero-padding check (LTP crypto_user01)
    let enc = crypto::encode_netlink_crypto_alg(
        b"sha256",
        b"sha256-generic",
        b"kernel",
        crypto::CRYPTO_ALG_TYPE_SHASH,
        1,
        100,
        64,
        32,
        0,
        0,
        0,
        0,
        b"shash",
    );
    let check_zeroed = |sl: &[u8]| {
        let nul = sl.iter().position(|&b| b == 0).unwrap();
        assert!(sl[nul..].iter().all(|&b| b == 0));
    };
    check_zeroed(&enc[0..64]);
    check_zeroed(&enc[64..128]);
    check_zeroed(&enc[128..192]);
    let (nm, drv, _t, _m) = crypto::parse_netlink_crypto_alg(&enc).unwrap();
    assert_eq!(nm, b"sha256");
    assert_eq!(drv, b"sha256-generic");

    // sockaddr_alg parse
    let mut sa = vec![0u8; 88];
    sa[0..2].copy_from_slice(&crypto::AF_ALG.to_le_bytes());
    sa[2..6].copy_from_slice(b"hash");
    sa[24..30].copy_from_slice(b"sha256");
    let (ty, alg, _, _) = crypto::parse_sockaddr_alg_bytes(&sa).unwrap();
    assert_eq!(ty, b"hash");
    assert_eq!(alg, b"sha256");
}

#[test]
fn test_bpf_verifier_bounded_loops_subprogs_helpers_btf_and_jit() {
    use bpf::*;

    let ins = |code: u8, dst: u8, src: u8, off: i16, imm: i32| BpfInsn {
        code,
        regs: (dst & 0x0f) | ((src & 0x0f) << 4),
        off,
        imm,
    };

    // 1. Bounded loop (r1 = 0; loop: if r1 >= 10 goto exit; r1 += 1; goto loop; exit: r0 = r1; ret)
    let bounded_loop = [
        ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 0),
        ins(BPF_JMP | BPF_JGE, 1, 0, 2, 10),
        ins(BPF_ALU64 | BPF_ADD, 1, 0, 0, 1),
        ins(BPF_JMP | BPF_JA, 0, 0, -3, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 0, 1, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut log = Vec::new();
    let res = verify_program_core(
        &bounded_loop,
        &vec![false; bounded_loop.len()],
        &vec![usize::MAX; bounded_loop.len()],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    );
    assert!(res.is_ok(), "bounded loop failed: {:?}", core::str::from_utf8(&log));
    let jit_loop = jit_encode(&bounded_loop).expect("jit bounded loop");
    assert!(!jit_loop.is_empty());

    // 2. Infinite loop rejection (r0 = 0; L: goto L)
    let inf_loop = [
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_JA, 0, 0, -1, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core(
        &inf_loop,
        &vec![false; inf_loop.len()],
        &vec![usize::MAX; inf_loop.len()],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    )
    .is_err());

    // 3. Reject unknown helper ID
    let bad_helper = [
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, 9999),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert_eq!(
        verify_program_core(
            &bad_helper,
            &vec![false; 2],
            &vec![usize::MAX; 2],
            &[],
            BPF_PROG_TYPE_SOCKET_FILTER,
            &mut log,
        ),
        Err(vfs::errno::EINVAL)
    );

    // 4. Reject ringbuf_reserve leak on exit; accept when submitted after NULL check
    let rb_meta = [BpfMapMeta {
        map_type: BPF_MAP_TYPE_RINGBUF,
        key_size: 0,
        value_size: 0,
        max_entries: 4096,
    }];
    let rb_leak = [
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 3),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 16),
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_RESERVE),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 1, 0), // if NULL skip; fallthrough leaks!
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core(
        &rb_leak,
        &[false, true, false, false, false, false, false, false],
        &[0, 0, 0, 0, 0, 0, 0, 0],
        &rb_meta,
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    )
    .is_err());

    let rb_ok = [
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 3),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 16),
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_RESERVE),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 4, 0), // if r0 == 0 goto exit
        ins(BPF_ALU64 | BPF_MOV | 0x08, 1, 0, 0, 0),
        ins(BPF_ST | BPF_MEM | 0x18, 1, 0, 0, 42),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_SUBMIT),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core(
        &rb_ok,
        &[false, true, false, false, false, false, false, false, false, false, false, false],
        &[0; 12],
        &rb_meta,
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    )
    .is_ok(), "rb_ok failed: {:?}", core::str::from_utf8(&log));

    // 5. Subprogram call (BPF_PSEUDO_CALL) + stack spill/fill + MOVSX + BPF_END + DIV/MOD JIT
    let subprog = [
        ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 0x1234),
        ins(BPF_ALU | BPF_END | 0x08, 1, 0, 0, 16),
        ins(BPF_STX | BPF_MEM | 0x18, 10, 1, -8, 0),
        ins(BPF_LDX | BPF_MEM | 0x18, 1, 10, -8, 0),
        ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 2),
        ins(BPF_ALU64 | BPF_MOD, 0, 0, 0, 7),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        // subprog at pc=7: sign-extend low byte & add 5
        ins(BPF_ALU64 | BPF_MOV | 0x08, 0, 1, 8, 0),
        ins(BPF_ALU64 | BPF_ADD, 0, 0, 0, 5),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core(
        &subprog,
        &[false; 10],
        &[usize::MAX; 10],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    )
    .is_ok(), "subprog failed: {:?}", core::str::from_utf8(&log));
    let jit_sub = jit_encode(&subprog).expect("jit subprog");
    assert!(jit_sub.len() > 20);
    let tag = compute_prog_tag(&subprog);
    assert_ne!(tag, [0u8; 8]);

    // 6. BTF validator + LPM prefix matcher
    let mut btf = Vec::new();
    btf.extend_from_slice(&BPF_BTF_MAGIC.to_le_bytes());
    btf.push(1);
    btf.push(0);
    btf.extend_from_slice(&24u32.to_le_bytes()); // hdr_len
    btf.extend_from_slice(&0u32.to_le_bytes());  // type_off
    btf.extend_from_slice(&16u32.to_le_bytes()); // type_len (1 INT type = 12+4 bytes)
    btf.extend_from_slice(&16u32.to_le_bytes()); // str_off
    btf.extend_from_slice(&5u32.to_le_bytes());  // str_len ("\0int\0")
    // btf_type (INT, name_off=1, info=1<<24, size=4, encoding=0)
    btf.extend_from_slice(&1u32.to_le_bytes());
    btf.extend_from_slice(&(1u32 << 24).to_le_bytes());
    btf.extend_from_slice(&4u32.to_le_bytes());
    btf.extend_from_slice(&0x20u32.to_le_bytes());
    btf.extend_from_slice(b"\0int\0");
    assert_eq!(validate_btf_bytes(&btf), Ok(1));
    btf[2] = 99; // bad version
    assert!(validate_btf_bytes(&btf).is_err());

    let q = [32u8, 0, 0, 0, 10, 20, 30, 40];
    let e_match = [24u8, 0, 0, 0, 10, 20, 30, 99];
    let e_miss = [24u8, 0, 0, 0, 10, 20, 31, 99];
    assert!(lpm_prefix_matches(&q, &e_match, 24));
    assert!(!lpm_prefix_matches(&q, &e_miss, 24));
}

#[test]
fn landlock_abi_v12_namespace_and_capability_monotonicity() {
    use landlock::*;
    assert_eq!(LANDLOCK_ABI_VERSION, 12);
    assert!(validate_ruleset_masks_v12(
        0, 0, 0, 0, 0, 0,
        LANDLOCK_PERMISSION_NAMESPACE_USE | LANDLOCK_PERMISSION_CAPABILITY_USE,
    ).is_ok());
    // Quiet bits must be subset of handled masks.
    assert!(validate_ruleset_masks_v12(0, 0, 0, LANDLOCK_ACCESS_FS_READ_FILE, 0, 0, LANDLOCK_PERMISSION_NAMESPACE_USE).is_err());
    // Empty ruleset must fail with ENOMSG.
    assert_eq!(validate_ruleset_masks_v12(0, 0, 0, 0, 0, 0, 0), Err(vfs::errno::ENOMSG));
    // Namespace rule validation.
    let clone_newuser = 0x1000_0000u64;
    let clone_newnet = 0x4000_0000u64;
    let clone_newuts = 0x0400_0000u64;
    assert_eq!(
        validate_namespace_rule(LANDLOCK_PERMISSION_NAMESPACE_USE, LANDLOCK_PERMISSION_NAMESPACE_USE, clone_newuser | clone_newnet, 0),
        Ok((clone_newuser | clone_newnet, 0))
    );
    assert_eq!(
        validate_namespace_rule(LANDLOCK_PERMISSION_NAMESPACE_USE, LANDLOCK_PERMISSION_NAMESPACE_USE, 0, 0),
        Err(vfs::errno::ENOMSG)
    );
    assert_eq!(
        validate_capability_rule(LANDLOCK_PERMISSION_CAPABILITY_USE, LANDLOCK_PERMISSION_CAPABILITY_USE, 1u64 << 12, 0),
        Ok((1u64 << 12, 0))
    );

    let mut dom = Landlock::new();
    dom.restrict(LandlockLayer {
        domain_id: 1,
        handled_fs: 0,
        handled_net: 0,
        scoped: 0,
        quiet_fs: 0,
        quiet_net: 0,
        quiet_scoped: 0,
        handled_permissions: LANDLOCK_PERMISSION_NAMESPACE_USE | LANDLOCK_PERMISSION_CAPABILITY_USE,
        allowed_ns_types: clone_newuser | clone_newnet,
        quiet_ns_types: clone_newuts,
        allowed_caps: (1u64 << 10) | (1u64 << 12),
        quiet_caps: 1u64 << 21,
        path_rules: vec![],
        net_rules: vec![],
    }).unwrap();
    assert!(dom.check_namespace(clone_newuser).is_ok());
    assert!(dom.check_namespace(clone_newuser | clone_newnet).is_ok());
    assert_eq!(dom.check_namespace(clone_newuts), Err(vfs::errno::EPERM));
    assert_eq!(dom.first_denying_ns_layer(clone_newuts), Some((1, true)));
    assert!(dom.check_capability(12).is_ok());
    assert_eq!(dom.check_capability(21), Err(vfs::errno::EPERM));
    assert_eq!(dom.first_denying_cap_layer(21), Some((1, true)));

    // Layer 2 allows clone_newuts + cap 21, but restricts to clone_newuser + cap 12 -> monotonicity!
    dom.restrict(LandlockLayer {
        domain_id: 2,
        handled_fs: 0,
        handled_net: 0,
        scoped: 0,
        quiet_fs: 0,
        quiet_net: 0,
        quiet_scoped: 0,
        handled_permissions: LANDLOCK_PERMISSION_NAMESPACE_USE | LANDLOCK_PERMISSION_CAPABILITY_USE,
        allowed_ns_types: clone_newuser | clone_newuts,
        quiet_ns_types: 0,
        allowed_caps: (1u64 << 12) | (1u64 << 21),
        quiet_caps: 0,
        path_rules: vec![],
        net_rules: vec![],
    }).unwrap();
    assert!(dom.check_namespace(clone_newuser).is_ok());
    assert!(dom.check_namespace(clone_newnet).is_err());
    assert!(dom.check_namespace(clone_newuts).is_err());
    assert!(dom.check_capability(12).is_ok());
    assert!(dom.check_capability(10).is_err());
    assert!(dom.check_capability(21).is_err());
}

#[test]
fn test_apply_capset_cred_child_userns_setpcap() {
    let base = perm::Cred {
        uid: 1000,
        gid: 1000,
        euid: 1000,
        egid: 1000,
        suid: 1000,
        sgid: 1000,
        fsuid: 1000,
        fsgid: 1000,
        cap_eff: 1u64 << perm::CAP_SETPCAP,
        cap_prm: 1u64 << perm::CAP_SETPCAP,
        cap_inh: 0,
        cap_bnd: perm::CAP_FULL,
        userns: 1,
        ngroups: 0,
        groups: [0; 64],
    };
    let want_inh = 1u64 << perm::CAP_SYS_ADMIN;
    let mut with_setpcap = base;
    assert_eq!(perm::apply_capset_cred(&mut with_setpcap, 0, 0, 0, want_inh), Ok(0));
    assert_eq!(with_setpcap.cap_inh, want_inh);
    assert_eq!(with_setpcap.cap_eff, 0);
    assert_eq!(with_setpcap.cap_prm, 0);

    let mut without_setpcap = base;
    without_setpcap.cap_eff = 0;
    assert_eq!(
        perm::apply_capset_cred(&mut without_setpcap, 0, 0, 0, want_inh),
        Err(vfs::errno::EPERM)
    );
}

#[test]
fn test_selinux_policy_context_and_avc() {
    use selinux::*;
    let p = validate_sec_context(b"u:r:shell:s0\0").expect("valid ctx");
    assert_eq!(p.user, "u");
    assert_eq!(p.role, "r");
    assert_eq!(p.ty, "shell");
    assert_eq!(p.mls.as_deref(), Some("s0"));
    assert_eq!(p.canonical, "u:r:shell:s0");
    assert!(validate_sec_context(b"invalid").is_err());
    assert!(validate_sec_context(b"").is_err());

    // Binary policydb magic blob.
    let mut blob = alloc::vec![0u8; 20];
    blob[0..4].copy_from_slice(&SELINUX_POLICYDB_MAGIC.to_le_bytes());
    blob[4..8].copy_from_slice(&8u32.to_le_bytes());
    blob[8..16].copy_from_slice(b"SE Linux");
    blob[16..20].copy_from_slice(&33u32.to_le_bytes());
    let bin_pol = parse_policy_load(&blob).expect("bin policydb");
    assert_eq!(bin_pol.version, 33);

    // Compact text TE policy + enforcing AVC + type_transition.
    let te = b"allow shell app_data:file { read write };\ndeny shell secret:file write;\ntype_transition shell tmp_t:file shell_tmp_t;\n";
    let pol = parse_policy_load(te).expect("te policy");
    let perm_av = compute_access(&pol, false, false, "shell", "secret", SECCLASS_FILE, FILE_PERM_WRITE, 1);
    assert_eq!(perm_av.allowed, u32::MAX);
    let enf_ok = compute_access(&pol, true, true, "shell", "app_data", SECCLASS_FILE, FILE_PERM_READ, 2);
    assert_ne!(enf_ok.allowed & FILE_PERM_READ, 0);
    let enf_deny = compute_access(&pol, true, true, "shell", "secret", SECCLASS_FILE, FILE_PERM_WRITE, 3);
    assert_eq!(enf_deny.allowed & FILE_PERM_WRITE, 0);

    let new_ctx = compute_create_context(&pol, "u:r:shell:s0", "u:object_r:tmp_t:s0", SECCLASS_FILE).expect("trans");
    assert_eq!(new_ctx, "u:object_r:shell_tmp_t:s0");
}

fn push_u32(v: &mut alloc::vec::Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_le_bytes());
}

fn push_empty_ebitmap(v: &mut alloc::vec::Vec<u8>) {
    push_u32(v, 8);
    push_u32(v, 0);
    push_u32(v, 0);
}

#[test]
fn test_selinux_policydb_genfs_and_lookup() {
    use selinux::*;
    // Build a minimal v30 MLS policydb with 2 roles, 3 types, 1 user, 1 level, 1 bpf genfs filesystem (2 entries).
    let mut b = alloc::vec::Vec::new();
    push_u32(&mut b, SELINUX_POLICYDB_MAGIC);
    push_u32(&mut b, 8);
    b.extend_from_slice(b"SE Linux");
    push_u32(&mut b, 30); // ver
    push_u32(&mut b, 1);  // cfg = MLS
    push_u32(&mut b, 8);  // nsym
    push_u32(&mut b, 7);  // nocon
    push_empty_ebitmap(&mut b); // policycaps
    push_empty_ebitmap(&mut b); // permissive_map
    // sym 0: commons (0), sym 1: classes (0)
    push_u32(&mut b, 0); push_u32(&mut b, 0);
    push_u32(&mut b, 0); push_u32(&mut b, 0);
    // sym 2: roles (1 entry: 1 -> object_r)
    push_u32(&mut b, 1); push_u32(&mut b, 1);
    push_u32(&mut b, 8); push_u32(&mut b, 1); push_u32(&mut b, 0);
    b.extend_from_slice(b"object_r");
    push_empty_ebitmap(&mut b); push_empty_ebitmap(&mut b);
    // sym 3: types (2 entries: 1 -> fs_bpf, 2 -> fs_bpf_net_shared)
    push_u32(&mut b, 2); push_u32(&mut b, 2);
    push_u32(&mut b, 6); push_u32(&mut b, 1); push_u32(&mut b, 0); push_u32(&mut b, 0);
    b.extend_from_slice(b"fs_bpf");
    push_u32(&mut b, 17); push_u32(&mut b, 2); push_u32(&mut b, 0); push_u32(&mut b, 0);
    b.extend_from_slice(b"fs_bpf_net_shared");
    // sym 4: users (1 entry: 1 -> u)
    push_u32(&mut b, 1); push_u32(&mut b, 1);
    push_u32(&mut b, 1); push_u32(&mut b, 1); push_u32(&mut b, 0);
    b.extend_from_slice(b"u");
    push_empty_ebitmap(&mut b);
    // mls_range(1 item: sens=1) + mls_level(sens=1)
    push_u32(&mut b, 1); push_u32(&mut b, 1); push_empty_ebitmap(&mut b);
    push_u32(&mut b, 1); push_empty_ebitmap(&mut b);
    // sym 5: bools (0)
    push_u32(&mut b, 0); push_u32(&mut b, 0);
    // sym 6: levels (1 entry: s0 -> sens 1)
    push_u32(&mut b, 1); push_u32(&mut b, 1);
    push_u32(&mut b, 2); push_u32(&mut b, 0);
    b.extend_from_slice(b"s0");
    push_u32(&mut b, 1); push_empty_ebitmap(&mut b);
    // sym 7: cats (0)
    push_u32(&mut b, 0); push_u32(&mut b, 0);
    // avtab (0), cond_list (0), role_trans (0), role_allow (0), filename_trans (0)
    push_u32(&mut b, 0);
    push_u32(&mut b, 0);
    push_u32(&mut b, 0);
    push_u32(&mut b, 0);
    push_u32(&mut b, 0);
    // ocontexts (7 empty)
    for _ in 0..7 { push_u32(&mut b, 0); }
    // genfs (1 fs = "bpf", 2 entries)
    push_u32(&mut b, 1);
    push_u32(&mut b, 3); b.extend_from_slice(b"bpf");
    push_u32(&mut b, 2);
    // "/" -> type 1 (fs_bpf)
    push_u32(&mut b, 1); b.extend_from_slice(b"/"); push_u32(&mut b, 0);
    push_u32(&mut b, 1); push_u32(&mut b, 1); push_u32(&mut b, 1);
    push_u32(&mut b, 1); push_u32(&mut b, 1); push_empty_ebitmap(&mut b);
    // "/net_shared" -> type 2 (fs_bpf_net_shared)
    push_u32(&mut b, 11); b.extend_from_slice(b"/net_shared"); push_u32(&mut b, 0);
    push_u32(&mut b, 1); push_u32(&mut b, 1); push_u32(&mut b, 2);
    push_u32(&mut b, 1); push_u32(&mut b, 1); push_empty_ebitmap(&mut b);

    let pol = parse_policy_load(&b).expect("parse v30 genfs");
    assert_eq!(pol.version, 30);
    assert_eq!(pol.genfs.len(), 2);
    assert_eq!(lookup_genfs(&pol, "bpf", "/").as_deref(), Some("u:object_r:fs_bpf:s0"));
    assert_eq!(lookup_genfs(&pol, "bpf", "/net_shared").as_deref(), Some("u:object_r:fs_bpf_net_shared:s0"));
    assert_eq!(lookup_genfs(&pol, "bpf", "/net_shared/prog_clatd").as_deref(), Some("u:object_r:fs_bpf_net_shared:s0"));
    assert_eq!(lookup_genfs(&pol, "bpf", "/net_shared2").as_deref(), Some("u:object_r:fs_bpf:s0"));
    assert_eq!(lookup_genfs(&pol, "proc", "/").as_deref(), None);
}

