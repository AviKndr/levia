{ config, lib, pkgs, ... }:

{
  nixpkgs.hostPlatform = "aarch64-linux";
  system.stateVersion = "25.05";

  # Direct stage-2 boot via pure-Rust / reference ARM64 Image:
  # root=/dev/vda rw init=/nix/var/nix/profiles/system/init
  boot.loader.grub.enable = false;
  boot.initrd.enable = false;
  boot.kernelModules = lib.mkForce [ ];
  boot.extraModulePackages = lib.mkForce [ ];
  boot.tmp.cleanOnBoot = true;

  # Skip kernel module & framebuffer console units (built-in drivers, no fbcon).
  systemd.services."systemd-modules-load".enable = false;
  systemd.services."kmod-static-nodes".enable = false;
  systemd.services."systemd-vconsole-setup".enable = false;
  systemd.services."systemd-fsck-root".enable = false;

  fileSystems."/" = {
    device = "/dev/vda";
    fsType = "ext4";
    options = [ "rw" "noatime" ];
  };

  # VirtIO-GPU hardware OpenGL (VirGL) via /run/opengl-driver.
  hardware.graphics.enable = true;

  # VirtIO-Net DHCP via systemd-networkd.
  networking.useNetworkd = true;
  networking.useDHCP = false;
  networking.firewall.enable = false;

  systemd.network.enable = true;
  systemd.network.networks."10-virtio" = {
    matchConfig.Name = "eth* en*";
    networkConfig.DHCP = "yes";
  };
}
