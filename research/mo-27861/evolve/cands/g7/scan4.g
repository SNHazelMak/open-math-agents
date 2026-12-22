OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g7/scan4.out";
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
  W(Concatenation(name, " L0 ", TInv(G), " sd", String(StructureDescription(G))));
  for i in [1 .. steps] do
    A := AutomorphismGroup(G);
    s := Size(A);
    if s > lim then W(Concatenation(name, " L", String(i), " CAP ", String(s))); return; fi;
    G := Image(IsomorphismPermGroup(A));
    G := Image(SmallerDegreePermutationRepresentation(G));
    W(Concatenation(name, " L", String(i), " ", TInv(G), " sd", String(StructureDescription(G))));
    if IsTrivial(Centre(G)) then W(Concatenation(name, " centreless")); return; fi;
  od;
end;
Tower("s64842", SmallGroup(648, 42), 6, 250000);
Tower("C27SL", DirectProduct(CyclicGroup(27), SL(2, 3)), 5, 250000);
Tower("C81SL", DirectProduct(CyclicGroup(81), SL(2, 3)), 5, 400000);
Tower("C54A4", DirectProduct(CyclicGroup(54), AlternatingGroup(4)), 5, 250000);
Tower("C81Q8", DirectProduct(CyclicGroup(81), QuaternionGroup(8)), 4, 250000);
Tower("C27D8", DirectProduct(CyclicGroup(27), DihedralGroup(8)), 4, 250000);
W("DONE");
QUIT;
