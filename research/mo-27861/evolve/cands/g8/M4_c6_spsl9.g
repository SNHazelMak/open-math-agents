M4_spsl := function(k)
  local P, S, f, D, e1, e2, gens;
  P := PGammaL(2, 8);
  S := DerivedSubgroup(P);
  f := First(AsList(P), x -> not x in S and Order(x) = 3);
  D := DirectProduct(P, CyclicGroup(IsPermGroup, 3^k));
  e1 := Embedding(D, 1);
  e2 := Embedding(D, 2);
  gens := List(GeneratorsOfGroup(S), x -> Image(e1, x));
  Add(gens, Image(e1, f) * MinimalGeneratingSet(Image(e2))[1]);
  return Subgroup(D, gens);
end;
CAND := DirectProduct(CyclicGroup(IsPermGroup, 6), M4_spsl(2));
