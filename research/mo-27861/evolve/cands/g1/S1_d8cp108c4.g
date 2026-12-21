CP2 := function(A, B)
  local D, a, b, N;
  a := First(Elements(Centre(A)), x -> Order(x) = 2);
  b := First(Elements(Centre(B)), x -> Order(x) = 2);
  D := DirectProduct(A, B);
  N := Subgroup(D, [Image(Embedding(D,1), a) * Image(Embedding(D,2), b)]);
  return Image(NaturalHomomorphismByNormalSubgroup(D, N));
end;CAND := DirectProduct(CP2(DihedralGroup(8), SmallGroup(108,26)), CyclicGroup(3));

