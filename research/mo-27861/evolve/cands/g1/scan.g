LoadPackage("autpgrp");
res:=[];
for n in [128] do
 for i in [1..NumberSmallGroups(n)] do
  G:=SmallGroup(n,i);
  if IsAbelian(G) or IsCyclic(Centre(G))=false and false then continue; fi;
  a:=Size(AutomorphismGroup(G));
  if a <= 4*n then Add(res,[n,i,a,Size(Centre(G))]); fi;
 od;
od;
PrintTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g1/scan128.txt", res, "\n");
res:=[];
for i in [1..NumberSmallGroups(729)] do
  G:=SmallGroup(729,i);
  if IsAbelian(G) then continue; fi;
  a:=Size(AutomorphismGroup(G));
  if a <= 9*729 then Add(res,[729,i,a,Size(Centre(G))]); fi;
od;
PrintTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g1/scan729.txt", res, "\n");
QUIT;
