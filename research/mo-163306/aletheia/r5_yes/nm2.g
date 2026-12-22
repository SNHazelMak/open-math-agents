LoadPackage("smallgrp");; SizeScreen([4000,24]);;
for idx in [2,5] do for h in [70,71] do
H := SmallGroup(96, h);; U := SmallGroup(64, 56);; A := AutomorphismGroup(U);;
homs := AllHomomorphismClasses(H, A);;
S := Image(IsomorphismPcGroup(SemidirectProduct(H, homs[idx], U)));; P := SylowSubgroup(S, 2);;
Print([h, idx], " |P|=", Size(P), " |P'|=", Size(DerivedSubgroup(P)), " class=", NilpotencyClassOfGroup(P), " d=", RankPGroup(P), "\n");
od; od;
QUIT;
