Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/L2p4_v1_lib.g");
V1Sanity(); for n in [64] do for i in [1..NrSmallGroups(n)] do V1One(n,i); od; Print(n," done ",V1Stats,"\n"); od; for n in [128] do for i in [1..600] do V1One(n,i); if i mod 100=0 then Print(n," ",i," ",V1Stats,"\n"); fi; od; od;
Print("FINAL ",V1Stats,"\n");
ScreenPass();

