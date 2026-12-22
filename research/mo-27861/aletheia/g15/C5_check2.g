LoadPackage("autpgrp");;
PcAut := G -> Image(IsomorphismPcGroup(AutomorphismGroup(G)));
P := function(a)
 local A,x,y,q,U,T,th;
 A:=AbelianGroup(IsPcGroup,[2^a,2]); x:=A.1; y:=A.2; q:=2^(a-2); U:=AutomorphismGroup(A); T:=CyclicGroup(IsPcGroup,2);
 th:=GroupHomomorphismByImages(A,A,[x,y],[x^(q+1)*y,x^(2*q)*y]);
 return SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[th]),A);
end;
Check := function(a)
 local G,H1,H2,q;
 q:=2^(a-2); G:=P(a); H1:=PcAut(G); H2:=PcAut(H1);
 Print("a=",a," |P|=",Size(G)," equal=",Size(H1)=Size(G)," nonfixed=",NilpotencyClassOfGroup(G)<>NilpotencyClassOfGroup(H1)," H1cl=",NilpotencyClassOfGroup(H1)," H1rk=",RankPGroup(H1)," H1der=",Size(DerivedSubgroup(H1))," H1Z=",AbelianInvariants(Centre(H1))," |H2|=",Size(H2)," ratio=",Size(H2)/Size(G)," p2=",IsPGroup(H2),"\n");
end;
for a in [7..10] do Check(a); od;
Print("DONE\n");
QUIT;
