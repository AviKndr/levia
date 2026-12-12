#!/usr/bin/env bash
set -euo pipefail

PHASE="${1:-desktop}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="${LEVIA_OUT_DIR:-/Users/avikndr/avos/build/distro-nix}"
BUILDER_NAME="${LEVIA_NIX_BUILDER:-levia-nix-builder}"

case "$PHASE" in
  base)    ATTR="image-base";    OUT_FILE="avos-nixos-base.ext4" ;;
  niri)    ATTR="image-niri";    OUT_FILE="avos-nixos-niri.ext4" ;;
  desktop) ATTR="image-desktop"; OUT_FILE="avos-nixos-desktop.ext4" ;;
  # Test-VM variants with serial root autologin (nixos/dev-vm.nix); the QEMU
  # harnesses (verify-phase.py, verify_track_b/c) need these.
  base-dev)    ATTR="image-base-dev";    OUT_FILE="avos-nixos-base-dev.ext4" ;;
  niri-dev)    ATTR="image-niri-dev";    OUT_FILE="avos-nixos-niri-dev.ext4" ;;
  desktop-dev) ATTR="image-desktop-dev"; OUT_FILE="avos-nixos-desktop-dev.ext4" ;;
  *)
    echo "Usage: $0 [base|niri|desktop|base-dev|niri-dev|desktop-dev]" >&2
    exit 1
    ;;
esac

mkdir -p "$OUT_DIR"

if ! docker context use colima >/dev/null 2>&1; then
  echo "Colima Docker context not active; attempting colima start..." >&2
  colima start
  docker context use colima >/dev/null
fi

# Keep one persistent builder container so /nix/store persists across phase builds
# without mounting an empty volume over the container image's /nix.
if ! docker ps -a --format '{{.Names}}' | grep -qx "$BUILDER_NAME"; then
  docker run -d \
    --name "$BUILDER_NAME" \
    -v "$REPO_ROOT:/work" \
    -v "$OUT_DIR:/out" \
    docker.io/nixos/nix:latest \
    sleep infinity >/dev/null
elif [ "$(docker inspect -f '{{.State.Running}}' "$BUILDER_NAME")" != "true" ]; then
  docker start "$BUILDER_NAME" >/dev/null
fi

echo "[build-image] Building nixosConfigurations for phase='$PHASE' ($ATTR) -> $OUT_DIR/$OUT_FILE"

docker exec "$BUILDER_NAME" sh -eu -c '
  mkdir -p /etc/nix
  cat > /etc/nix/nix.conf <<EOF
experimental-features = nix-command flakes
filter-syscalls = false
sandbox = false
substituters = https://cache.nixos.org https://niri.cachix.org https://nix-cache.duxlabs.dev
trusted-public-keys = cache.nixos.org-1:6NCHdD59X431o0gWypbMrAURkbJ16ZPMQFGspcDShjY= niri.cachix.org-1:Wv0OmO7PsuocRKzfDoJ3mulSl7Z6oezYhGhR+3W2964= dux-1:lrBykuzHKu9F6WsCbK83C9/uOrfqUY1kflRZtrUcMF0=
EOF
  cd /work/levia_os
  nix build \
    --accept-flake-config \
    "path:/work/levia_os#packages.aarch64-linux.'"$ATTR"'" \
    -o "/tmp/result-'"$PHASE"'"
  cp -fL "/tmp/result-'"$PHASE"'" "/out/'"$OUT_FILE"'"
  chmod 0644 "/out/'"$OUT_FILE"'"
  ls -lh "/out/'"$OUT_FILE"'"
'
