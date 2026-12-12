"""Pick the NixOS disk image a QEMU test harness should boot.

The harnesses log in through serial root autologin, which only the test-VM
images have (levia_os/nixos/dev-vm.nix, built by `levia_os/build-image.sh
<flavor>-dev`). Release images built since the dev/release split ask for a
password, so booting one here would hang at the login prompt.
"""
import os
import sys


def nixos_test_image(out_dir: str, flavor: str = "desktop") -> str:
    dev = os.path.join(out_dir, f"avos-nixos-{flavor}-dev.ext4")
    if os.path.exists(dev):
        return dev
    legacy = os.path.join(out_dir, f"avos-nixos-{flavor}.ext4")
    if os.path.exists(legacy):
        print(
            f"[vm_images] WARNING: {os.path.basename(dev)} absent; using release image {legacy}. "
            "It logs in unattended only if it predates the dev/release split "
            f"(build the test image with: levia_os/build-image.sh {flavor}-dev)",
            file=sys.stderr,
        )
        return legacy
    return dev
