# Order-3 symmetric (sigma: a->b, b->(ab)^-1) class-3 quotient of <a,b | a^8, Comm(a,b)^8>, |P|=1024,
# so that the three maximal subgroups are automatically isomorphic and only M ~ Phi(P) is approximated.
Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^8, Comm(a,b)^8];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 3));
end;

