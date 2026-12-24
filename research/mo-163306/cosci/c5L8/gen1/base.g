SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
da:=O6Mark11();; p:=da[1];; m:=da[2];; n:=da[3];; d:=Intersection(m,n);;
gs:=List(da[4],x->ClosureGroup(n,x));;
xs:=Concatenation([m,n],gs);;
s:=ClosureGroup(Centre(m),Centre(n));;
bc:=List(xs,x->x/Centre(x));;
Print("bottom orders ",Size(s)," ",List(bc,Size)," ranks and centre ",List(bc,x->[AbelianInvariants(x),AbelianInvariants(Centre(x)),List(LowerCentralSeries(x),Size),Number(AsList(x),a->a^2=One(a))]),"\n");
Print("second quotient ",List(xs,x->IdGroup(x/s)),"\n");
Print("isomorphic kernels mod centers? ",IsomorphismGroups(bc[1],bc[2])<>fail,"\n");
Print("isomorphic lines mod centers? ",IsomorphismGroups(bc[3],bc[4])<>fail,"\n");
Print("S presentation ",GeneratorsOfGroup(s),"\n");
for x in xs do
 Print("c-rank by central lines ",Collected(List(AsList(Centre(x)),y->[Number(AsList(x),a->a^2=y),y in DerivedSubgroup(x),y in FrattiniSubgroup(x)])),"\n");
od;
QUIT;
