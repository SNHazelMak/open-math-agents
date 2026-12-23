Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/L2p4_v1_lib.g");
for n in [3125,16807,243,625,2401] do for i in [1..NrSmallGroups(n)] do V1One(n,i); od; Print(n," done ",V1Stats,"\n"); od; for i in [1..504] do V1One(729,i); if i mod 50=0 then Print(729," ",i," ",V1Stats,"\n"); fi; od;
Print("FINAL ",V1Stats,"\n");
ScreenPass();

