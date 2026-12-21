Z0CentProd := function(P, m)
  local Z, k, D, e1, e2, z, c;
  Z := Centre(P); k := Size(Z);
  D := DirectProduct(P, CyclicGroup(IsPermGroup, m));
  e1 := Embedding(D, 1); e2 := Embedding(D, 2);
  z := Image(e1, MinimalGeneratingSet(Z)[1]);
  c := Image(e2, MinimalGeneratingSet(Source(e2))[1]);
  return Image(NaturalHomomorphismByNormalSubgroup(D, Subgroup(D, [z * c^(m/k)])));
end;
CAND := Z0CentProd(PerfectGroup(IsPermGroup, 1080, 1), 27);

