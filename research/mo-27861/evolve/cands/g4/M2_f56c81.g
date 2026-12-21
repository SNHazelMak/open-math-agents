F56C := function(m)
  local H, D, f, C, P, gens;
  H := Image(IsomorphismPcGroup(SmallGroup(168,43)));
  D := DerivedSubgroup(H);
  f := First(H, x -> Order(x) = 3 and not x in D);
  C := CyclicGroup(IsPcGroup, 3^m);
  P := DirectProduct(H, C);
  gens := List(GeneratorsOfGroup(D), g -> Image(Embedding(P,1), g));
  Add(gens, Image(Embedding(P,1), f) * Image(Embedding(P,2), C.1));
  return Image(IsomorphismPcGroup(Subgroup(P, gens)));
end;
CAND := F56C(4);
