# Sigma-closed class-4 quotient tuned with fourth-power commutator relators.
Candidate := function()
  local g3F, g3a, g3b, g3c, g3s, g3rels, g3G, g3q;
  g3F := FreeGroup("a", "b");
  g3a := g3F.1; g3b := g3F.2;
  g3c := Comm(g3a,g3b);
  g3s := g3w -> MappedWord(g3w, [g3a,g3b],
    [g3b,(g3a*g3b)^-1]);
  g3q := (g3a^4*g3b^4)^2;
  g3rels := [g3a^16, g3c^2, g3q];
  g3rels := Concatenation(g3rels, List(g3rels,g3s),
    List(g3rels,g3w -> g3s(g3s(g3w))));
  g3G := g3F / g3rels;
  return Image(EpimorphismPGroup(g3G,2,4));
end;
