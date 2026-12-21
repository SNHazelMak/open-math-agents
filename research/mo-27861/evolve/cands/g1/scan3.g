LoadPackage("autpgrp");
f:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g1/scan3.txt"; PrintTo(f,"");
for n in [729, 2187] do
for i in [1..Minimum(NumberSmallGroups(n),600)] do
  G:=SmallGroup(n,i);
  if IsAbelian(G) then continue; fi;
  a:=Size(AutomorphismGroup(G));
  if a <= 2*n then AppendTo(f,[n,i,a,Size(Centre(G))],"\n"); fi;
od; od;
AppendTo(f,"done\n");
QUIT;
