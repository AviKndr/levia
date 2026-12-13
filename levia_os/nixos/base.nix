{ config, lib, pkgs, ... }:

{
  networking.hostName = "avos";
  time.timeZone = "UTC";
  i18n.defaultLocale = "en_US.UTF-8";

  services.dbus.implementation = "broker";
  services.resolved.enable = true;

  # Bounded volatile journald for fast boot and QEMU soak tests without disk bloat.
  services.journald.settings.Journal = {
    Storage = "volatile";
    RuntimeMaxUse = "64M";
  };

  nix.enable = true;
  nix.package = pkgs.nix;
  nix.settings = {
    experimental-features = [ "nix-command" "flakes" ];
    sandbox = true;
    substituters = [
      "https://cache.nixos.org"
      "https://niri.cachix.org"
      "https://nix-cache.duxlabs.dev"
    ];
    trusted-public-keys = [
      "cache.nixos.org-1:6NCHdD59X431o0gWypbMrAURkbJ16ZPMQFGspcDShjY="
      "niri.cachix.org-1:Wv0OmO7PsuocRKzfDoJ3mulSl7Z6oezYhGhR+3W2964="
      "dux-1:lrBykuzHKu9F6WsCbK83C9/uOrfqUY1kflRZtrUcMF0="
    ];
    # Only root may act as a trusted Nix user: a trusted user can add
    # substituters and import unsigned store paths, which is root-equivalent.
    # nixos/dev-vm.nix adds @wheel for test VMs.
    trusted-users = [ "root" ];
  };

  users.mutableUsers = true;
  users.users.avos = {
    isNormalUser = true;
    home = "/home/avos";
    extraGroups = [ "wheel" "video" "render" "input" "audio" ];
  };

  security.sudo.wheelNeedsPassword = true;
  security.polkit.enable = true;

  environment.systemPackages = with pkgs; [
    bashInteractive
    coreutils
    curl
    e2fsprogs
    git
    home-manager
    iproute2
    kmod
    libdrm
    mesa-demos
    pciutils
    procps
    strace
    usbutils
  ];

  # Offline Nix sandbox verification derivation (exercises userns/mountns/pidns/chroot/seccomp).
  environment.etc."avos-sandbox-test/default.nix".text = ''
    let
      bash = builtins.storePath "${pkgs.bash}";
      coreutils = builtins.storePath "${pkgs.coreutils}";
    in
    derivation {
      name = "avos-sandbox-test";
      system = "aarch64-linux";
      builder = "''${bash}/bin/sh";
      args = [
        "-c"
        "''${coreutils}/bin/echo AVOS_NIX_SANDBOX_OK > $out"
      ];
    }
  '';
}
