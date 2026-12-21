# Sigma-closed class-4 quotient with C8 x C8 abelianization; its C4-kernels have
# abelianization and centre close to the Frattini subgroup while retaining full
# order-3 symmetry on the three maximal subgroups.
Candidate := function()
  local F, a, b, s, rels, G;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  rels := [a^8, Comm(a,b)^2];
  rels := Concatenation(rels, List(rels, s), List(rels, w -> s(s(w))));
  G := F / rels;
  return Image(EpimorphismPGroup(G, 2, 4));
end;
