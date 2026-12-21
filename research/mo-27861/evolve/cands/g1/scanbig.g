LoadPackage("autpgrp");
f:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g1/scanbig.txt"; PrintTo(f,"");
for i in [1..600] do
  G:=SmallGroup(256,i);
  if RankPGroup(G)>2 then AppendTo(f,"rank3 at 256,",i,"\n"); break; fi;
  a:=Size(AutomorphismGroup(G));
  if a <= 256 then AppendTo(f,[256,i,a,Size(Centre(G))],"\n"); fi;
od;
for i in [1..4000] do
  G:=SmallGroup(512,i);
  if RankPGroup(G)>2 then AppendTo(f,"rank3 at 512,",i,"\n"); break; fi;
  a:=Size(AutomorphismGroup(G));
  if a <= 512 then AppendTo(f,[512,i,a,Size(Centre(G))],"\n"); fi;
od;
AppendTo(f,"done\n");
QUIT;
