{ pkgs, systemToplevel, label ? "avos-nixos", imageSizeMB ? 4096 }:

let
  closure = pkgs.closureInfo { rootPaths = [ systemToplevel ]; };
in
pkgs.runCommand "${label}.ext4"
  {
    nativeBuildInputs = [
      pkgs.e2fsprogs
      pkgs.fakeroot
      pkgs.nix
      pkgs.rsync
    ];
    passthru = { inherit closure systemToplevel; };
  }
  ''
    set -euo pipefail

    root="$PWD/rootfs"
    mkdir -p "$root"/{bin,dev,etc,home,mnt,nix/store,nix/var/nix/builds,nix/var/nix/db,nix/var/nix/gcroots,nix/var/nix/profiles,nix/var/nix/temproots,proc,root,run,sbin,sys,tmp,usr,var}
    chmod 1777 "$root/tmp"

    # Marker required by NixOS stage-2 activation script.
    : > "$root/etc/NIXOS"

    # Populate closure into /nix/store preserving modes, symlinks, and hardlinks.
    while IFS= read -r path; do
      cp -a "$path" "$root/nix/store/"
    done < "${closure}/store-paths"

    # Link active system profile and direct kernel stage-2 /sbin/init target.
    ln -s "${systemToplevel}" "$root/nix/var/nix/profiles/system-1-link"
    ln -s "system-1-link" "$root/nix/var/nix/profiles/system"
    ln -s "/nix/var/nix/profiles/system/init" "$root/sbin/init"

    # Populate SQLite Nix store DB so nix-build / nix-daemon work out of the box inside VM.
    export HOME="$PWD/nix-home"
    export NIX_CONF_DIR="$PWD/nix-conf"
    mkdir -p "$HOME" "$NIX_CONF_DIR"
    NIX_STATE_DIR="$root/nix/var/nix" nix-store --load-db < "${closure}/registration"

    # Size blocks and inodes with generous headroom for Nix store files + VM builds.
    num_inodes=$(find "$root" | wc -l)
    target_inodes=$((num_inodes + 262144))
    used_mb=$(du -sm "$root" | cut -f1)
    min_mb=${toString imageSizeMB}
    size_mb=$((used_mb + 1024))
    if [ "$size_mb" -lt "$min_mb" ]; then
      size_mb="$min_mb"
    fi

    # Build raw ext4 image deterministically under fakeroot (no host mount/loop required).
    fakeroot /bin/sh -eu -c '
      chown -R 0:0 "$1"
      mke2fs -t ext4 -d "$1" -L "$2" -N "$5" -O ^orphan_file "$3" "$4"
    ' _ "$root" "${label}" "$out" "''${size_mb}M" "$target_inodes"

    e2fsck -fn "$out"
  ''
