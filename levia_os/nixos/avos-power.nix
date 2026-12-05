{ config, lib, pkgs, ... }:

let
  avosDaemons = pkgs.stdenv.mkDerivation {
    pname = "avos-daemons";
    version = "0.1.0";
    src = ../daemons;
    nativeBuildInputs = [ pkgs.rustc ];
    buildPhase = ''
      rustc --edition 2021 -O --crate-type rlib --crate-name avos_daemons src/lib.rs -o libavos_daemons.rlib
      for b in avos-lifecycled avos-dozed avos-memd; do
        rustc --edition 2021 -O --extern avos_daemons=libavos_daemons.rlib -L . src/bin/"$b".rs -o "$b"
      done
    '';
    installPhase = ''
      mkdir -p $out/bin
      cp avos-lifecycled avos-dozed avos-memd $out/bin/
    '';
  };
in
{
  environment.systemPackages = [ avosDaemons ];

  # Load optional kernel modules when booting the desktop image under stock Linux 6.18.66 oracle.
  # Under pure-Rust Lane B (built-in drivers, no matching kernel-modules tree), this exits 0 immediately.
  systemd.services.avos-oracle-modules = {
    description = "Load stock Linux oracle kernel modules when present";
    wantedBy = [ "sysinit.target" ];
    before = [ "sysinit.target" "systemd-udevd.service" "avos-lifecycled.service" "avos-memd.service" "avos-dozed.service" ];
    unitConfig.DefaultDependencies = false;
    serviceConfig = {
      Type = "oneshot";
      RemainAfterExit = true;
    };
    script = ''
      kver="$(${pkgs.coreutils}/bin/uname -r)"
      mdir="/run/current-system/kernel-modules/lib/modules/$kver"
      if [ -d "$mdir" ]; then
        for m in zram erofs overlay dm_mod dm_verity virtio_gpu virtio_input virtio_snd; do
          ${pkgs.kmod}/bin/modprobe -d /run/current-system/kernel-modules -q "$m" || true
        done
      fi
    '';
  };

  systemd.services.avos-lifecycled = {
    description = "AvOS App Lifecycle, 5-Tier cgroups, Standby Buckets & Clipboard Guard";
    wantedBy = [ "multi-user.target" ];
    after = [ "sysinit.target" "avos-oracle-modules.service" ];
    path = [ pkgs.wl-clipboard pkgs.wireplumber pkgs.psmisc pkgs.coreutils ];
    serviceConfig = {
      ExecStart = "${avosDaemons}/bin/avos-lifecycled serve";
      Restart = "on-failure";
      RestartSec = "1s";
      RuntimeDirectory = "avos";
      RuntimeDirectoryMode = "0755";
      AmbientCapabilities = "CAP_SYS_ADMIN CAP_SYS_NICE CAP_BPF";
    };
  };

  systemd.services.avos-dozed = {
    description = "AvOS Light/Deep Doze, SystemSuspend & eBPF Network Gate";
    wantedBy = [ "multi-user.target" ];
    after = [ "avos-lifecycled.service" ];
    wants = [ "avos-lifecycled.service" ];
    serviceConfig = {
      ExecStart = "${avosDaemons}/bin/avos-dozed serve";
      Restart = "on-failure";
      RestartSec = "1s";
      RuntimeDirectory = "avos";
      RuntimeDirectoryPreserve = "yes";
      AmbientCapabilities = "CAP_WAKE_ALARM CAP_BLOCK_SUSPEND CAP_BPF CAP_SYS_ADMIN CAP_NET_ADMIN";
    };
  };

  systemd.services.avos-memd = {
    description = "AvOS PSI Memory Reclaim, zram Swap & Non-Destructive Snapshot/Resume";
    wantedBy = [ "multi-user.target" ];
    after = [ "avos-lifecycled.service" "avos-oracle-modules.service" ];
    wants = [ "avos-lifecycled.service" ];
    path = [ pkgs.util-linux pkgs.kmod pkgs.criu pkgs.coreutils ];
    serviceConfig = {
      ExecStart = "${avosDaemons}/bin/avos-memd serve";
      Restart = "on-failure";
      RestartSec = "1s";
      RuntimeDirectory = "avos";
      RuntimeDirectoryPreserve = "yes";
      StateDirectory = "avos/snapshots";
      AmbientCapabilities = "CAP_SYS_ADMIN CAP_SYS_PTRACE CAP_CHECKPOINT_RESTORE CAP_DAC_OVERRIDE";
    };
  };
}
