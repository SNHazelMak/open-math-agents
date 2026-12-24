SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
data:=O6Mark11();; p:=data[1];; m:=data[2];; n:=data[3];; d:=Intersection(m,n);;
gs:=List(data[4],x->ClosureGroup(n,x));; 
xs:=Concatenation([m,n],gs);;
z:=Omega(Centre(p),2,1);;
Print("order ",List(xs,Size)," R ",GeneratorsOfGroup(z)," inv ",List(xs,h->Number(AsList(h),a->a^2=One(a)))," quotient ",IsCyclic(p/m)," ",IsElementaryAbelian(p/n),"\n");
sg:=function(x)
 return [AbelianInvariants(x),AbelianInvariants(Centre(x)),List(LowerCentralSeries(x),Size),AbelianInvariants(FrattiniSubgroup(x)),Collected(List(AsList(x),Order))];
end;;
for h in xs do
 Print("centre ",GeneratorsOfGroup(Centre(h))," centre in D ",IsSubset(d,Centre(h))," sig ",sg(h),"\n");
 Print("quotients ");
 for a in AsList(Omega(Centre(h),2,1)) do if a<>One(p) then
  Print(a,"=>",sg(h/Subgroup(h,[a])),"\n");
 fi; od;
od;
for h in xs do
 Print("quo R ",sg(h/z)," inv cosets ",Collected(List(Filtered(AsList(h),a->a^2 in z),a->[a^2,a in d])),"\n");
od;
QUIT;
