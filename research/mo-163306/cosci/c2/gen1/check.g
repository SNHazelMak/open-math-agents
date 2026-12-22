SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Read("cosci/c1/test1/cand_stem.g");;
P1:=Candidate();; a1:=Pcgs(P1);;
M1:=Subgroup(P1,a1{[1,2,4,5,6,7,8,10,11,12]});; N1:=Subgroup(P1,a1{[3..12]});;
B1:=[P1,M1,N1,Intersection(M1,N1)];;
Read("aletheia/r8_yes/cand_128_1621.g");;
A1:=Marking8();;
Read("aletheia/r8_yes/cand_256_53064.g");;
A2:=Marking8();;
OurG:=function(m)
 local t;
 t:=EvTriples(m[1]);
 return t[1]{First(t[2],x->x[1]=m[3])[2]};
end;;
Dump1:=function(m)
 local G,P,M,N,D,T,V,a,bc,i;
 P:=m[1]; M:=m[2]; N:=m[3]; D:=m[4]; G:=OurG(m);
 Print("P ", Size(P)," ab ",AbelianInvariants(P)," D ",IdGroup(D)," [M',N',J] ",List([DerivedSubgroup(M),DerivedSubgroup(N),Intersection(DerivedSubgroup(M),DerivedSubgroup(N))],Size),"\n");
 T:=[M,N,G[1],G[2],G[3]];
 V:=List(T,EvInv);
 for i in [1..14] do
  a:=List(V,x->x[i]);
  if a[1]<>a[2] or Length(Set(a{[3..5]}))>1 then Print("fail ",i,"\n"); fi;
 od;
 Print("ab ",List(T,AbelianInvariants), " class ", List(T,NilpotencyClassOfGroup), " Z ",List(T,X->AbelianInvariants(Centre(X)))," squares' ",List(T,X->Size(Agemo(DerivedSubgroup(X),2))),"\n");
 Print("action ",List(G,X->[Index(DerivedSubgroup(X),DerivedSubgroup(N)),Index(ClosureGroup(DerivedSubgroup(X),FrattiniSubgroup(N)),FrattiniSubgroup(N))]),"\n");
 Print("D intersections ",List(T,X->[Size(Intersection(D,Centre(X))),Index(D,Intersection(D,FrattiniSubgroup(X)))]),"\n");
 Print("counts ", List(T,X->List([2,4,8],j->Number(AsList(X),x->IsOne(x^j)))),"\n");
 Print("MN iso ", EvInv(M)=EvInv(N) and IsBijective(GroupHomomorphismByImages(M,N,a1{[1,2,4,5,6,7,8,10,11,12]},a1{[3,4,6,5,9,8,7,11,10,12]})),"\n");
end;;
if not IsBound(Skip1) then
 for m1 in [A1,A2,B1] do Dump1(m1); od;
 Print("visited 3\n");
fi;
