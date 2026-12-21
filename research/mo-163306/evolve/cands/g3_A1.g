# g3_A1 (parent copy; class-5 variant gave |P|=2^18, invalid). Sigma-symmetric 2-quotient with exponent-16 relator a^16 and class 4 (order-3 symmetry on the
# maximal subgroups is inherited because the relator set is sigma-closed); |P| = 4096.
Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^16, Comm(a,b)^2, (a^4*b^4)^2];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 4));
end;
