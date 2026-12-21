# g2_A3: sigma-symmetric (a->b->(ab)^-1) 2-generator quotient: a^8, [a,b]^2, [[a,b],a]^2, class-4 2-quotient.
# Relators closed under sigma, so G1 ~= G2 ~= G3 and N = Phi(P) as in island A.
g2_A3_Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^8, Comm(a, b)^2, Comm(Comm(a, b), a)^2];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 4));
end;
Candidate := g2_A3_Candidate;
