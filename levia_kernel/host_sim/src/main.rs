// SPDX-License-Identifier: Apache-2.0
//! CLI entrypoint for `levia-host-sim` (`sim_cli`).

use levia_host_sim::run_suite;

fn main() {
    let mut suite = String::from("all");
    let mut seed: u64 = 0x1357_2468_abcd_ef01;
    let mut steps: usize = 200;

    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--suite" => {
                if let Some(v) = args.next() {
                    suite = v;
                }
            }
            "--seed" => {
                if let Some(v) = args.next() {
                    seed = v.parse().expect("valid --seed u64");
                }
            }
            "--steps" => {
                if let Some(v) = args.next() {
                    steps = v.parse().expect("valid --steps usize");
                }
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(2);
            }
        }
    }

    match run_suite(&suite, seed, steps) {
        Ok(msg) => println!("HOST_SIM_PASS: {msg}"),
        Err(err) => {
            eprintln!("HOST_SIM_FAIL: {err}");
            std::process::exit(1);
        }
    }
}
