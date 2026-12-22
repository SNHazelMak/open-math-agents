# Stretch both nonzero directions of P0/N0 from C2 to C4, so every
# element of order dividing two in the pullback projects into N0.
PullbackCandidateData := function()
  local P0,N0,M0,pairs,Ns,Ms,V,f,C,h,T,eP,eC,gens,L,fp;
  P0 := SmallGroup(128,696);
  Ns := Filtered(NormalSubgroups(P0),H -> Index(P0,H)=4 and
           IsSubset(H,FrattiniSubgroup(P0)) and IdGroup(H)=[32,22]);
  Ms := Filtered(NormalSubgroups(P0),H -> Index(P0,H)=4 and
           IsCyclic(P0/H) and IdGroup(H)=[32,22]);
  pairs := Filtered(Cartesian(Ns,Ms),a -> Index(P0,Intersection(a[1],a[2]))=16);
  N0 := pairs[1][1]; M0 := pairs[1][2];
  f := NaturalHomomorphismByNormalSubgroup(P0,N0);
  V := Image(f);
  C := AbelianGroup(IsPcGroup,[4,4]);
  h := GroupHomomorphismByImages(C,V,IndependentGeneratorsOfAbelianGroup(C),
           IndependentGeneratorsOfAbelianGroup(V));
  T := DirectProduct(P0,C); eP := Embedding(T,1); eC := Embedding(T,2);
  gens := List(GeneratorsOfGroup(P0),u -> Image(eP,u)*
              Image(eC,PreImagesRepresentative(h,Image(f,u))));
  Append(gens,List(GeneratorsOfGroup(Kernel(h)),u -> Image(eC,u)));
  L := Subgroup(T,gens);
  fp := RestrictedMapping(Projection(T,1),L);
  return [L,PreImage(fp,N0),PreImage(fp,M0)];
end;

Candidate := function()
  return PullbackCandidateData()[1];
end;
