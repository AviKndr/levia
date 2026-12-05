{ config, lib, ... }:

{
  programs.dank-material-shell = {
    enable = true;
    systemd.enable = true;
    niri.includes.enable = true;
  };

  # Keep user-mutable DMS runtime config directory ready and writable.
  home.activation.ensureDmsConfigDir = lib.hm.dag.entryAfter [ "writeBoundary" ] ''
    mkdir -p "$HOME/.config/DankMaterialShell" "$HOME/.config/dms"
    chmod -R u+rwX "$HOME/.config/DankMaterialShell" "$HOME/.config/dms" 2>/dev/null || true
  '';
}
