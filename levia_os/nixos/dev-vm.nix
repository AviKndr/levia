{ config, lib, pkgs, ... }:

# Opt-in development/test VM credentials and serial autologin.
# Never import in production/release images.
{
  users.users.root.initialPassword = "avos";
  users.users.avos.initialPassword = "avos";
  security.sudo.wheelNeedsPassword = lib.mkForce false;
  nix.settings.trusted-users = [ "@wheel" ];

  # Unattended graphical session for the niri phase (release images greet).
  services.greetd.settings.initial_session = lib.mkIf (config.services.greetd.enable && !(config.programs.dms-greeter.enable or false)) {
    command = "${pkgs.niri}/bin/niri-session";
    user = "avos";
  };

  # Keep serial autologin strictly on ttyAMA0 for unattended QEMU test harnesses.
  systemd.services."serial-getty@ttyAMA0" = {
    overrideStrategy = "asDropin";
    serviceConfig = {
      ExecStart = [
        ""
        "@${pkgs.util-linux}/sbin/agetty agetty --login-program ${pkgs.shadow}/bin/login --autologin root --noclear --keep-baud %I 115200,38400,9600 vt220"
      ];
    };
  };
}
