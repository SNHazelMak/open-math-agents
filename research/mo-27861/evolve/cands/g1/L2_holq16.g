L2H := QuaternionGroup(16);
L2A := AutomorphismGroup(L2H);
L2P := IsomorphismPcGroup(L2A);
L2S := SemidirectProduct(Image(L2P), InverseGeneralMapping(L2P), L2H);
CAND := Image(IsomorphismPcGroup(L2S));
