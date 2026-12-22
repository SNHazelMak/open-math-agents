CAND := CallFuncList(function()
  local N, iso, R, S, H, B, G;
  N := SmallGroup(125,3);
  iso := IsomorphismPermGroup(AutomorphismGroup(N));
  R := DerivedSubgroup(Image(iso));
  S := ComplementClassesRepresentatives(R,PCore(R,5))[1];
  H := Normalizer(S,SylowSubgroup(S,2));
  B := Group(List(GeneratorsOfGroup(H),x -> PreImagesRepresentative(iso,x)));
  G := Image(IsomorphismPcGroup(SemidirectProduct(B,N)));
  return DirectProduct(DihedralGroup(8),G);
end, []);
