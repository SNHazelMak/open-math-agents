Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/Lop_check7lib.g");
for n in [3..6] do Run7(3,n,[1..NrSmallGroups(3^n)],3,4096); od;
for n in [3..5] do Run7(5,n,[1..NrSmallGroups(5^n)],3,4096); od;
for n in [3..4] do Run7(7,n,[1..NrSmallGroups(7^n)],3,2000); od;
QUIT_GAP(0);

