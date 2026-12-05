{ pkgs, ... }:

{
  home.username = "avos";
  home.homeDirectory = "/home/avos";
  home.stateVersion = "25.05";

  programs.home-manager.enable = true;

  home.packages = with pkgs; [
    fastfetch
    htop
  ];
}
