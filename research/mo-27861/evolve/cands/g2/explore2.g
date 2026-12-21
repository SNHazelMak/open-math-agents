LogTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/explore2.log");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/levels.g");
P := function(G) local A; A:=Image(IsomorphismPermGroup(G)); return Image(SmallerDegreePermutationRepresentation(A)); end;
L := List(M1LEV, Group);
for k in [3..5] do
  G := L[k]; I := P(G/Centre(G));
  Print("lvl",k-1," Inn id=",IdGroup(I)," Z(I)=",Size(Centre(I))," |AutI|=",Size(AutomorphismGroup(I)),"\n");
  # complement-like: is G = H x Z?
  Print("  normal compl of Z? ", Length(Filtered(NormalSubgroups(G), N->Size(N)*Size(Centre(G))=Size(G) and Size(Intersection(N,Centre(G)))=1)),"\n");
od;
R := function(name, Q) local a; a := Size(AutomorphismGroup(Q)); Print(name," |Q|=",Size(Q)," Z=",AbelianInvariants(Centre(Q))," |Aut|=",a," ratio=",a/Size(Q),"\n"); end;
for k in [2..5] do
  G := L[k];
  for N in NormalSubgroups(Centre(G)) do
    if Size(N) > 1 and Size(N) < Size(Centre(G)) and Size(G)/Size(N) >= 512 then R(Concatenation("lvl",String(k-1)," /Zsub",String(Size(N))), P(G/N)); fi;
  od;
  for N in Filtered(NormalSubgroups(G), N->Index(G,N) in [2,3]) do
    if Size(Centre(N)) > 1 and Size(N) >= 512 then R(Concatenation("lvl",String(k-1)," idx",String(Index(G,N))), P(N)); fi;
  od;
od;
QUIT;
