{
  description = "AvOS Starter Distro (NixOS + Home Manager + Niri + Dux/DMS 2.0)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

    home-manager = {
      url = "github:nix-community/home-manager";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    niri = {
      url = "github:sodiboo/niri-flake";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    dms = {
      url = "github:duxlabs-dev/dux-shell/master";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    dms-greeter = {
      url = "github:duxlabs-dev/dux-greeter/master";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    dux-files = {
      url = "github:duxlabs-dev/dux-files/master";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = inputs@{ self, nixpkgs, home-manager, niri, dms, dms-greeter, dux-files, ... }:
    let
      system = "aarch64-linux";
      pkgs = import nixpkgs {
        inherit system;
        config.allowUnfree = true;
      };

      mkAvosSystem = { extraModules ? [ ], homeModules ? [ ] }:
        nixpkgs.lib.nixosSystem {
          inherit system;
          specialArgs = { inherit inputs; };
          modules = [
            ./nixos/hardware-avos-virt.nix
            ./nixos/base.nix
            home-manager.nixosModules.home-manager
            {
              home-manager = {
                useGlobalPkgs = true;
                useUserPackages = true;
                extraSpecialArgs = { inherit inputs; };
                users.avos.imports = [ ./home/base.nix ] ++ homeModules;
              };
            }
          ] ++ extraModules;
        };

      mkExt4Image = { nixosConfig, label, imageSizeMB }:
        import ./nixos/mkimage.nix {
          inherit pkgs label imageSizeMB;
          systemToplevel = nixosConfig.config.system.build.toplevel;
        };
    in
    {
      nixosConfigurations = {
        avos-base = mkAvosSystem { };

        avos-base-dev = mkAvosSystem {
          extraModules = [ ./nixos/dev-vm.nix ];
        };

        avos-niri = mkAvosSystem {
          extraModules = [
            niri.nixosModules.niri
            ./nixos/niri.nix
          ];
          homeModules = [
            ./home/niri.nix
          ];
        };

        avos-niri-dev = mkAvosSystem {
          extraModules = [
            niri.nixosModules.niri
            ./nixos/niri.nix
            ./nixos/dev-vm.nix
          ];
          homeModules = [
            ./home/niri.nix
          ];
        };

        avos-desktop = mkAvosSystem {
          extraModules = [
            niri.nixosModules.niri
            ./nixos/niri.nix
            dms.nixosModules.dank-material-shell
            dms-greeter.nixosModules.dank-greeter
            ./nixos/desktop.nix
            ./nixos/avos-power.nix
          ];
          homeModules = [
            ./home/niri.nix
            dms.homeModules.dank-material-shell
            dms.homeModules.niri
            ./home/desktop.nix
          ];
        };

        avos-desktop-dev = mkAvosSystem {
          extraModules = [
            niri.nixosModules.niri
            ./nixos/niri.nix
            dms.nixosModules.dank-material-shell
            dms-greeter.nixosModules.dank-greeter
            ./nixos/desktop.nix
            ./nixos/avos-power.nix
            ./nixos/dev-vm.nix
          ];
          homeModules = [
            ./home/niri.nix
            dms.homeModules.dank-material-shell
            dms.homeModules.niri
            ./home/desktop.nix
          ];
        };
      };

      packages.${system} = {
        image-base = mkExt4Image {
          nixosConfig = self.nixosConfigurations.avos-base;
          label = "avos-nixos-base";
          imageSizeMB = 2048;
        };

        image-niri = mkExt4Image {
          nixosConfig = self.nixosConfigurations.avos-niri;
          label = "avos-nixos-niri";
          imageSizeMB = 4096;
        };

        image-desktop = mkExt4Image {
          nixosConfig = self.nixosConfigurations.avos-desktop;
          label = "avos-nixos-desktop";
          imageSizeMB = 6144;
        };

        # Test-VM images (nixos/dev-vm.nix: serial root autologin, known
        # passwords). The QEMU harnesses boot these; never ship them.
        image-base-dev = mkExt4Image {
          nixosConfig = self.nixosConfigurations.avos-base-dev;
          label = "avos-nixos-base";
          imageSizeMB = 2048;
        };

        image-niri-dev = mkExt4Image {
          nixosConfig = self.nixosConfigurations.avos-niri-dev;
          label = "avos-nixos-niri";
          imageSizeMB = 4096;
        };

        image-desktop-dev = mkExt4Image {
          nixosConfig = self.nixosConfigurations.avos-desktop-dev;
          label = "avos-nixos-desktop";
          imageSizeMB = 6144;
        };

        default = self.packages.${system}.image-desktop;
      };
    };
}
