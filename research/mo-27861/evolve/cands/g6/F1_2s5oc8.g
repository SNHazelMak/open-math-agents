# 2.S5 o C8 (order 960): central perturbation of the fixed point (240,189)=C2xS5.
CentralProd := function(G, m)
  local C, D, z, c, N;
  C := CyclicGroup(IsPermGroup, m);
  D := DirectProduct(G, C);
  z := Image(Embedding(D, 1), First(AsList(Centre(G)), x -> Order(x) = 2));
  c := Image(Embedding(D, 2), GeneratorsOfGroup(C)[1]^(m/2));
  N := Subgroup(D, [z * c]);
  return Image(NaturalHomomorphismByNormalSubgroup(D, N));
end;CAND := CentralProd(SmallGroup(240, 89), 8);

