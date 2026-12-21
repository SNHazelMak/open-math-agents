# g1_A1: sigma-symmetric 2-generator group with exponent 8 (a^8, [a,b]^2) and class 4 (c=4 p-quotient).
# Same order-3 automorphism sigma: a->b->(ab)^-1 as seedA, so G1 ~= G2 ~= G3 and N = Phi(P).
g1_A1_Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^8, Comm(a, b)^2];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 4));
end;
Candidate := g1_A1_Candidate;
