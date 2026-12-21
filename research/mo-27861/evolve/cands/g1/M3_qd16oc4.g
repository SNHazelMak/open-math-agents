M3H := DirectProduct(SmallGroup(16,8), CyclicGroup(IsPcGroup,4));
M3z := First(Elements(Centre(M3H)), x -> Order(x)=2 and not x in Image(Embedding(M3H,1)) and not x in Image(Embedding(M3H,2)));
CAND := Image(NaturalHomomorphismByNormalSubgroup(M3H, Subgroup(M3H,[M3z])));
CAND := Image(IsomorphismPcGroup(CAND));
