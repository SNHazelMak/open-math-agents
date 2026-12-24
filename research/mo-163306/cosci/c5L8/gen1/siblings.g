SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
da:=O6Mark11();; p:=da[1];; m:=da[2];; n:=da[3];;
s:=ClosureGroup(Centre(m),Centre(n));;
q:=m/s;; y:=DirectProduct(q,CyclicGroup(2));;
Print("candidate Y ",IdGroup(y)," M/S ",IdGroup(q)," N/S ",IdGroup(n/s)," quotients ",Collected(List(Filtered(AsList(Omega(Centre(y),2,1)),a->a<>One(y)),a->IdGroup(y/Subgroup(y,[a])))),"\n");
Print("seed kernel / center ",List([m,n],h->IdGroup(h/Centre(h))),"\n");
for h in [m,n] do
 Print("layer intersections ",List([FrattiniSubgroup(h),DerivedSubgroup(h)],a->GeneratorsOfGroup(Intersection(a,s))),"\n");
od;
QUIT;
