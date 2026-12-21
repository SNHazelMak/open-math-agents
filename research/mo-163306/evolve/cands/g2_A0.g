# Sigma-closed power-commutator twist.
Candidate := function()
  local F, a, b, s, rels, G, c;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  c := Comm(a,b);
  s := w -> MappedWord(w, [a,b], [b,(a*b)^-1]);
  rels := [a^8, c^2];
  rels := Concatenation(rels, List(rels,s), List(rels,w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G,2,5));
end;
