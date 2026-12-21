L2S := SmallGroup(24,3); L2C := CyclicGroup(IsPcGroup, 4);
L2D := DirectProduct(L2S, L2S, L2C);
L2z := Centre(L2S).1;
L2a := Image(Embedding(L2D,1), L2z); L2b := Image(Embedding(L2D,2), L2z);
L2c := Image(Embedding(L2D,3), L2C.1^2);
L2N := Subgroup(L2D, [L2a*L2b, L2a*L2c]);
CAND := Image(NaturalHomomorphismByNormalSubgroup(L2D, L2N));
