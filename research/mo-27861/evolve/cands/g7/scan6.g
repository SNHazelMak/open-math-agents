OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g7/scan6.out";
PrintTo(OUT, "");
W := function(s) AppendTo(OUT, s, "\n"); end;
Tower := function(name, G0, steps, lim)
  local G, A, i, s;
  G := Image(IsomorphismPermGroup(G0));
  W(Concatenation(name, " L0 ", String(Size(G)), " z", String(Size(Centre(G))), " sd", String(StructureDescription(G))));
  for i in [1 .. steps] do
    A := AutomorphismGroup(G);
    s := Size(A);
    if s > lim then W(Concatenation(name, " L", String(i), " CAP ", String(s))); return; fi;
    G := Image(SmallerDegreePermutationRepresentation(Image(IsomorphismPermGroup(A))));
    W(Concatenation(name, " L", String(i), " ", String(Size(G)), " z", String(Size(Centre(G))), " sd", String(StructureDescription(G))));
    if IsTrivial(Centre(G)) then W(Concatenation(name, " cz")); return; fi;
  od;
end;
Tower("A4C16", DirectProduct(AlternatingGroup(4), CyclicGroup(16)), 4, 200000);
Tower("A4C32", DirectProduct(AlternatingGroup(4), CyclicGroup(32)), 3, 200000);
Tower("A4C64", DirectProduct(AlternatingGroup(4), CyclicGroup(64)), 3, 400000);
Tower("A4C48", DirectProduct(AlternatingGroup(4), CyclicGroup(48)), 3, 200000);
Tower("SLC32", DirectProduct(SL(2, 3), CyclicGroup(32)), 3, 200000);
W("DONE");
QUIT;
