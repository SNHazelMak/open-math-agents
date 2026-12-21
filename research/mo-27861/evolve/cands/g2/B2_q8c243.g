B2Q := Image(IsomorphismPermGroup(QuaternionGroup(8)));
B2a := First(AutomorphismGroup(B2Q), a -> Order(a) = 3);
B2C := CyclicGroup(243);
CAND := Image(IsomorphismPcGroup(SemidirectProduct(B2C, GroupHomomorphismByImages(B2C, Group(B2a), [MinimalGeneratingSet(B2C)[1]], [B2a]), B2Q)));
