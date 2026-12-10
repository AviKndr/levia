{ config, lib, pkgs, ... }:

# Opt-in development/test VM credentials and serial autologin.
# Never import in production/release images.
{
  users.users.root.initialPassword = "avos";
  users.users.avos.initialPassword = "avos";
  security.sudo.wheelNeedsPassword = lib.mkForce false;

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
