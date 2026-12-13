{ config, lib, pkgs, ... }:

{
  programs.niri = {
    enable = true;
    package = pkgs.niri;
  };
  services.libinput.enable = true;
  security.rtkit.enable = true;

  # Allow seat session startup cleanly on tty1 during Phase N2 (disabled in desktop.nix when dms-greeter is enabled).
  services.greetd = lib.mkIf (!(config.programs.dms-greeter.enable or false)) {
    enable = true;
    settings = {
      default_session = {
        command = "${pkgs.tuigreet}/bin/tuigreet --time --cmd ${pkgs.niri}/bin/niri-session";
        user = "greeter";
      };
      # No initial_session (autologin) here: release images must ask for a
      # login. nixos/dev-vm.nix adds it for unattended test VMs.
    };
  };

  environment.systemPackages = with pkgs; [
    foot
    fuzzel
    wayland-utils
    weston
    xwayland-satellite
  ];
}
