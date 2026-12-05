{ config, lib, pkgs, inputs, ... }:

{
  programs.dank-material-shell = {
    enable = true;
    systemd.enable = true;
  };

  programs.dms-greeter = {
    enable = true;
    compositor.name = "niri";
    logs.save = true;
  };

  services.pipewire = {
    enable = true;
    alsa.enable = true;
    alsa.support32Bit = false;
    pulse.enable = true;
    wireplumber.enable = true;
  };

  xdg.portal = {
    enable = true;
    extraPortals = with pkgs; [
      xdg-desktop-portal-gnome
      xdg-desktop-portal-gtk
    ];
  };

  fonts.packages = with pkgs; [
    inter
    jetbrains-mono
    noto-fonts
    noto-fonts-color-emoji
    material-symbols
  ];

  environment.systemPackages = with pkgs; [
    inputs.dux-files.packages.${pkgs.stdenv.hostPlatform.system}.default
    pavucontrol
    wireplumber
    alsa-utils
    python3
    wl-clipboard
    cliphist
    grim
    slurp
    erofs-utils
    fsverity-utils
    composefs
    cryptsetup
    criu
    iputils
    socat
    psmisc
    util-linux
  ];
}
