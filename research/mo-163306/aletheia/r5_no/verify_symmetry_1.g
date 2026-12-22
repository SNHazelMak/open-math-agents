SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
L:=FreeGroup(6);;
t:=L.1;; d:=L.2;; h:=L.3;; a:=L.4;; x:=L.5;; y:=L.6;;
r:=[t^4,d^2,h^2,a^2,x^2,y^2,Comm(d,t)/h,Comm(h,t)/a,Comm(d,h)];;
for z in [a,x,y] do Append(r,List(GeneratorsOfGroup(L),w->Comm(z,w))); od;
Q:=L/r;; ep:=EpimorphismPGroup(Q,2,5);; P:=Image(ep);;
gens:=List(GeneratorsOfGroup(Q),z->Image(ep,z));;
t:=gens[1];; d:=gens[2];; h:=gens[3];; a:=gens[4];; x:=gens[5];; y:=gens[6];;
D:=Group(d,h,a);; N:=ClosureGroup(D,t);; M:=ClosureGroup(D,[x*t^2,y]);;
tau:=GroupHomomorphismByImages(P,P,gens,[t,d,h,a,y,x*y]);;
Gs:=List([x,y,x*y],z->ClosureGroup(N,z));;
Print("P=",IdGroup(P)," P/M=",IdGroup(P/M)," P/N=",IdGroup(P/N)," M,N=",List([M,N],IdGroup)," D correct=",Intersection(M,N)=D,"\n");
Print("tau is bijective=",IsBijective(tau)," order=",Order(tau)," N fixed=",Image(tau,N)=N," M moved=",Image(tau,M)<>M," action=",List(Gs,g->Position(Gs,Image(tau,g))),"\n");
Print("marked lines=",List([M,Image(tau,M),Image(tau^2,M)],U->Filtered([1..3],k->IsSubset(Gs[k],Centralizer(U,D)))),"\n");
for i in [1..NumberSmallGroups(8)] do
 B:=SmallGroup(8,i);
 if not IsAbelian(B) then
   for U in MaximalSubgroups(B) do
     Print(IdGroup(B)," D=",IdGroup(U)," twisted=",Number(Difference(Elements(B),Elements(U)),z->Order(z)=2)," untwisted=",Number(Elements(U),z->Order(z)<=2),"\n");
   od;
 fi;
od;
QUIT;
