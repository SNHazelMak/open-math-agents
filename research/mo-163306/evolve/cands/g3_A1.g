# Sigma-symmetric 2-quotient: a^16, [a,b]^4 and (a^4b^4)^4 relators, class 6 target; order-3 symmetry inherited via sigma-closed relator set.
Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^16, Comm(a,b)^4, (a^4*b^4)^4];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 6));
end;
