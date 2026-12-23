Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_scan.g");
for j in [3..6] do Lodd4Scan(3,j,1,NrSmallGroups(3^j)); od;
for j in [3..5] do Lodd4Scan(5,j,1,NrSmallGroups(5^j)); od;
for j in [3..4] do Lodd4Scan(7,j,1,NrSmallGroups(7^j)); od;
Print("COMPLETE\n");
QUIT_GAP(0);
