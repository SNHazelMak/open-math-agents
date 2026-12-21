LoadPackage("autpgrp");
f:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/P0scan_648.txt"; PrintTo(f,"");
t0:=Runtime();
for n in [648,1296] do
for i in [1..Minimum(NumberSmallGroups(n),100000)] do
  if Runtime()-t0 > 1500000 then AppendTo(f,"timeout at ",n," ",i,"\n"); break; fi;
  G:=SmallGroup(n,i);
  if IsAbelian(G) then continue; fi;
  Z:=Centre(G);
  if Size(Z)=1 then continue; fi;
  A:=AutomorphismGroup(G);
  a:=Size(A);
  if a <= 1*n then
    zA:=-1; if a<=20000 then zA:=Size(Centre(Image(IsomorphismPermGroup(A)))); fi;
    AppendTo(f,[n,i,a,Size(Z),zA],"\n");
  fi;
od; od;
AppendTo(f,"done ",Runtime()-t0,"\n");
QUIT;
