LogTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/explore.log");
P := function(G) local A; A:=Image(IsomorphismPermGroup(G)); return Image(SmallerDegreePermutationRepresentation(A)); end;
L := [P(SmallGroup(729,94))];
for k in [1..4] do Add(L, P(AutomorphismGroup(L[k]))); od;
for k in [1..5] do Print(k-1," ",Size(L[k])," Z=",AbelianInvariants(Centre(L[k]))," D=",Size(DerivedSubgroup(L[k]))," ab=",AbelianInvariants(L[k])," deg=",NrMovedPoints(L[k]),"\n"); od;
PrintTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/levels.g", "M1LEV := ", List(L, G->GeneratorsOfGroup(G)), ";\n");
# quotients by minimal central subgroups and Aut sizes
for k in [2..5] do
  G := L[k];
  for N in Filtered(NormalSubgroups(Centre(G)), N->Size(N) in [2,3]) do
    Q := P(G/N);
    Print("lvl",k-1," mod ",Size(N)," in D:",IsSubset(DerivedSubgroup(G),N)," |Q|=",Size(Q)," Z=",AbelianInvariants(Centre(Q))," |AutQ|=",Size(AutomorphismGroup(Q)),"\n");
  od;
od;
QUIT;
