# Seed A: sigma-symmetric 2-generator group (order-3 automorphism a->b->(ab)^-1 permutes the maximal subgroups,
# so G1 ~= G2 ~= G3 automatically with N = Phi(P)); only M ~= Phi(P) remains.
Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^4, Comm(a, b)^2];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 4));
end;
