SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
P:=SmallGroup(128,696);;
phi:=FrattiniSubgroup(P);;
norms:=Filtered(NormalSubgroups(P),H->Size(H)=32 and IsSubset(H,phi) and AbelianInvariants(P/H)=[2,2]);;
nvis:=0;;
for N in norms do
 Ms:=Filtered(NormalSubgroups(P),H->Size(H)=32 and AbelianInvariants(P/H)=[4] and Size(ClosureGroup(H,N))=128 and IdGroup(H)=IdGroup(N));
 if Ms=[] then continue; fi;
 G:=Filtered(MaximalSubgroups(P),H->IsSubset(H,N));
 nvis:=nvis+1;
 Print("pair ",nvis," Z2 ",List(G,X->Size(UpperCentralSeries(X)[2]))," g3 ",List(G,X->Size(LowerCentralSeries(X)[3]))," classMN ",List(Concatenation(Ms,[N]),NilpotencyClassOfGroup),"\n");
od;
Print("visited ",nvis,"\n");
QUIT;
