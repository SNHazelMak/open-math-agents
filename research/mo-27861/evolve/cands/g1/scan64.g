LoadPackage("autpgrp");
res:=[];
for n in [32,64,243] do
 for i in [1..NumberSmallGroups(n)] do
  G:=SmallGroup(n,i);
  if IsAbelian(G) then continue; fi;
  A:=AutomorphismGroup(G);
  if Size(A) <= 4*n then Add(res,[n,i,Size(A),Size(Centre(G)),IsAbelian(A)]); fi;
 od;
od;
PrintTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g1/scan64.txt", res, "\n");
QUIT;
