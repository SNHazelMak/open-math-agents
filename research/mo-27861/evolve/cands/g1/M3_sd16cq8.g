M3H := function()
  local A, B, D, z1, z2, N;
  A := SmallGroup(16,8); B := SmallGroup(8,4);
  D := DirectProduct(A, B);
  z1 := Image(Embedding(D,1), First(Elements(Centre(A)), x -> Order(x) = 2));
  z2 := Image(Embedding(D,2), First(Elements(Centre(B)), x -> Order(x) = 2));
  N := Subgroup(D, [z1*z2]);
  return Image(NaturalHomomorphismByNormalSubgroup(D, N));
end;
CAND := M3H();
