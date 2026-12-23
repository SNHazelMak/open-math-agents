Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lpg3_lib.g");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lpg3_run.g");
ScreenSelfTest();
x := First(LPG3_IDS, y -> y[1] = 128);
Lpg3Run(128, x[2]{Filtered([1..Length(x[2])], j -> j mod 3 = 1)}, false);
Print("DONE\n");
QUIT_GAP(0);
