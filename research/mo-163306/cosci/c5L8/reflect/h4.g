SizeScreen([4000,24]);; LoadPackage("smallgrp");;
y := DirectProduct(SmallGroup(128,1019), CyclicGroup(2));;
Print("Id(SG(128,1019)xC2) = ", IdGroup(y), "\n");
y0 := SmallGroup(256,27002);;
Print("central involution quotients of Y0: ", Collected(List(Filtered(AsList(Omega(Centre(y0),2,1)), a -> a <> One(y0)), a -> IdGroup(y0/Subgroup(y0,[a])))), "\n");
Print("Frattini orders: ", Size(FrattiniSubgroup(SmallGroup(128,1019))), " ", Size(FrattiniSubgroup(SmallGroup(128,2151))), "\n");
QUIT;
