S3_cp := function()
  local A, B, D, z;
  A := SmallGroup(240,89); B := SmallGroup(240,90);
  D := DirectProduct(A,B);
  z := Image(Embedding(D,1), First(Elements(Centre(A)), x->Order(x)=2)) *
       Image(Embedding(D,2), First(Elements(Centre(B)), x->Order(x)=2));
  return Image(NaturalHomomorphismByNormalSubgroup(D, Subgroup(D,[z])));
end;
CAND := S3_cp();
