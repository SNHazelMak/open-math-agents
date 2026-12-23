Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/Lop_check6lib.g");
for n in [1..6] do RunLop(3,n,[1..NrSmallGroups(3^n)],true); od;
for n in [1..5] do RunLop(5,n,[1..NrSmallGroups(5^n)],true); od;
for n in [1..4] do RunLop(7,n,[1..NrSmallGroups(7^n)],true); od;
QUIT_GAP(0);

