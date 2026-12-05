//! `levia-netd` — eBPF-native Android network policy daemon (`fwmark` FIB rules,
//! per-UID routing tables, LPM CIDR filters, and `BPF_CGROUP_INET4_CONNECT`).

use avos_daemons::netd::{
    build_newroute_table4, build_newrule_fwmark, build_newrule_uid_range, LpmIpv4Key,
};
use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    let rule = build_newrule_fwmark(1, 10500, 0x100, 0xffff, 100);
    let uid_rule = build_newrule_uid_range(2, 11000, 10000, 19999, 101);
    let route = build_newroute_table4(3, [10, 10, 0, 0], 16, None, 2, 100, 10);
    let lpm = LpmIpv4Key {
        prefixlen: 24,
        addr: [10, 10, 0, 0],
    }
    .to_bytes();

    if args.iter().any(|a| a == "--check") {
        println!(
            "levia-netd ok: fwmark_rule={}B uid_rule={}B route={}B lpm_key={}B",
            rule.len(),
            uid_rule.len(),
            route.len(),
            lpm.len()
        );
        return;
    }

    eprintln!(
        "levia-netd: prepared policy rule ({}B), uid rule ({}B), table route ({}B)",
        rule.len(),
        uid_rule.len(),
        route.len()
    );
}
