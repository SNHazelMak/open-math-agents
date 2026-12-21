M3Q := SmallGroup(16,8);
M3P := DirectProduct(M3Q, M3Q);
M3d := Subgroup(M3P, List(GeneratorsOfGroup(Centre(M3Q)), g -> Image(Embedding(M3P,1),g)*Image(Embedding(M3P,2),g)));
CAND := Image(IsomorphismPcGroup(Image(NaturalHomomorphismByNormalSubgroup(M3P, M3d))));
