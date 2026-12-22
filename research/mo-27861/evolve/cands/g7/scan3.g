OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g7/scan3.out";
PrintTo(OUT, "");
W := function(s) AppendTo(OUT, s, "\n"); end;
TInv := function(G)
  local id;
  if Size(G) <= 2000 and IdGroupsAvailable(Size(G)) then id := IdGroup(G); else id := [0, 0]; fi;
  return Concatenation(String(Size(G)), " z", String(Size(Centre(G))), " d", String(Size(DerivedSubgroup(G))), " e", String(Exponent(G)), " ab", String(AbelianInvariants(G/DerivedSubgroup(G))), " id", String(id));
end;
Tower := function(name, G0, steps, lim)
  local G, A, i, s;
  G := Image(IsomorphismPermGroup(G0));
  W(Concatenation(name, " L0 ", TInv(G)));
  for i in [1 .. steps] do
    A := AutomorphismGroup(G);
    s := Size(A);
    if s > lim then W(Concatenation(name, " L", String(i), " CAP ", String(s))); return; fi;
    G := Image(IsomorphismPermGroup(A));
    G := Image(SmallerDegreePermutationRepresentation(G));
    W(Concatenation(name, " L", String(i), " ", TInv(G), " sd", String(StructureDescription(G))));
  od;
end;
for k in [4, 5, 6, 7] do
  Tower(Concatenation("C22xC", String(3^k)), DirectProduct(ElementaryAbelianGroup(4), CyclicGroup(IsPermGroup, 3^k)), 4, 400000);
od;
W("DONE");
QUIT;
