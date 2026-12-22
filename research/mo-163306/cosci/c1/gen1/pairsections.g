OnlyPairs:=true;;
Read("cosci/c1/gen1/sections.g");
CheckPairs:=function(P,N)
  local L,p;
  L:=Filtered(MaximalSubgroups(P),g->IsSubgroup(g,N));
  for p in Combinations(L,2) do SecProbe(P,p[1],p[2]); od;
end;;
P0:=SmallGroup(128,696);;
M0:=EvKernelsToC4(P0);; t0:=EvTriples(P0);;
N0:=First(t0[2],t->ForAny(M0,m->Size(ClosureGroup(m,t[1]))=128 and EvIso(m,t[1])))[1];;
CheckPairs(P0,N0);
Read("evolve/cands/g9_A1.g");
P0:=Candidate();; CheckPairs(P0,Subgroup(P0,Pcgs(P0){[3..10]}));
Print("PAIRDONE\n"); QUIT;
