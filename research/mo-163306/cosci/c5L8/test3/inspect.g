SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
da:=O6Mark11();; p:=da[1];; m:=da[2];; n:=da[3];; d:=Intersection(m,n);;
s:=ClosureGroup(Centre(m),Centre(n));;
pi:=NaturalHomomorphismByNormalSubgroup(p,s);;
q:=Image(pi);; qm:=Image(pi,m);; qn:=Image(pi,n);; qd:=Image(pi,d);;
qq:=List(da[4],x->Image(pi,ClosureGroup(n,x)));;
Print("Original gens mod S: ",List(Pcgs(p),x->Image(pi,x)),"\n");
for x in Concatenation([q,qm,qn,qd],qq) do
  Print("size ",Size(x)," gens ",Pcgs(x)," centre ",Pcgs(Centre(x))," derived ",Pcgs(DerivedSubgroup(x))," fratt ",Pcgs(FrattiniSubgroup(x))," ab ",AbelianInvariants(x)," inv ",Number(x,u->u^2=One(x)),"\n");
  for g in Pcgs(x) do
    Print(g," : ",g^2," | ",List(Pcgs(x),h->Comm(g,h)),"\n");
  od;
od;
y:=DirectProduct(qm,CyclicGroup(2));;
z:=First(AsList(Centre(y)),u->Order(u)=2 and IdGroup(y/Subgroup(y,[u]))=[128,2151]);;
Print("z=",z," in derived ",z in DerivedSubgroup(y)," roots ",Number(y,u->u^2=z)," centre ",Pcgs(Centre(y))," fratt ",Pcgs(FrattiniSubgroup(y)),"\n");
Print("S lines M,N,D ",List([m,n,d],x->Pcgs(Centre(x))),"\n");
QUIT;
