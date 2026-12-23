Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lpg3_lib.g");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lpg3_run.g");
ScreenSelfTest();
for x in LPG3_IDS do if x[1] <= 32 then Lpg3Run(x[1], x[2], true); fi; od;
for x in LPG3_IDS do if x[1] = 64 then Lpg3Run(x[1], x[2], false); fi; od;
for x in LPG3_IDS do if x[1] = 729 then Lpg3Run(x[1], x[2], false); fi; od;
Print("DONE\n");
QUIT_GAP(0);
