CoverPerm := function(n)
  local F;
  F := SchurCover(SymmetricGroup(n));
  return Image(SmallerDegreePermutationRepresentation(Image(IsomorphismPermGroup(F))));
end;
CentralInvolution := G -> First(Elements(Centre(G)), x -> Order(x) = 2);
C4Glue := function(G)
  local C, D, c, N, hom;
  C := CyclicGroup(IsPermGroup, 4);
  D := DirectProduct(G, C);
  c := Image(Embedding(D,2), C.1);
  N := Subgroup(D, [Image(Embedding(D,1), CentralInvolution(G)) * c^2]);
  hom := NaturalHomomorphismByNormalSubgroup(D, N);
  return rec(hom := hom, D := D, c := c);
end;
Isoclinic := function(G)
  local r, H, g, gens, emb;
  r := C4Glue(G);
  emb := Embedding(r.D, 1);
  H := DerivedSubgroup(G);
  g := First(GeneratorsOfGroup(G), x -> not x in H);
  gens := List(GeneratorsOfGroup(H), h -> Image(r.hom, Image(emb, h)));
  Add(gens, Image(r.hom, Image(emb, g) * r.c));
  return Image(SmallerDegreePermutationRepresentation(Group(gens)));
end;CP2 := function(A, B)
  local D, N;
  D := DirectProduct(A, B);
  N := Subgroup(D, [Image(Embedding(D,1), CentralInvolution(A)) * Image(Embedding(D,2), CentralInvolution(B))]);
  return Image(SmallerDegreePermutationRepresentation(Image(NaturalHomomorphismByNormalSubgroup(D, N))));
end;
CAND := CP2(CoverPerm(5), CoverPerm(5));
