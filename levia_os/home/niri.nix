{ ... }:

{
  programs.niri.settings = {
    outputs."Virtual-1" = {
      scale = 1.5;
      mode = {
        width = 1920;
        height = 1200;
      };
    };

    layout.border.enable = true;
    prefer-no-csd = true;
    hotkey-overlay.skip-at-startup = true;

    binds = {
      "Mod+T".action.spawn = "foot";
      "Mod+Return".action.spawn = "foot";
      "Mod+D".action.spawn = "fuzzel";
      "Mod+Q".action.close-window = [ ];
      "Mod+Shift+E".action.quit = [ ];
    };
  };
}
