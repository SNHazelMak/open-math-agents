SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Diagnose t8 failures: report which part of K <= R(G_v) <= F, R(G_v) = K[C_v,N]<c^2> fails,
# and whether G_v \ N contains an involution; also compare with [C_v,G_v] version.
Rfun:=function(G) local d; d:=DerivedSubgroup(G);
  return ClosureGroup(CommutatorSubgroup(d,G),FrattiniSubgroup(d)); end;;
Diag:=function(P)
  local ms,M,N,D,H,F,K,hom,Gs,G,C,RG,sq,inv,mx,idN,out;
  out:=[];
  ms:=List(GQuotients(P,CyclicGroup(4)),Kernel);
  mx:=MaximalSubgroups(P);
  for N in Set(List(Combinations(mx,2),y->Intersection(y[1],y[2]))) do
    if not IsNormal(P,N) or Size(P)/Size(N)<>4 then continue; fi;
    idN:=IdGroup(N);
    for M in ms do
      if Size(Intersection(M,N))*16<>Size(P) or IdGroup(M)<>idN then continue; fi;
      D:=Intersection(M,N); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
      if not (IsElementaryAbelian(D/F) and Exponent(N/F)=4) then continue; fi;
      K:=Rfun(N);
      hom:=NaturalHomomorphismByNormalSubgroup(P,N);
      Gs:=List(Filtered(AllSubgroups(Image(hom)),y->Size(y)=2),y->PreImage(hom,y));
      for G in Gs do
        C:=DerivedSubgroup(G); RG:=Rfun(G);
        sq:=ClosureGroup(K,Concatenation(GeneratorsOfGroup(CommutatorSubgroup(C,N)),List(AsList(C),c->c^2)));
        inv:=First(AsList(G),y->Order(y)=2 and not y in N)<>fail;
        Add(out,[IdGroup(N),inv,IsSubgroup(RG,K),IsSubgroup(F,RG),RG=sq,Size(RG),Size(sq),Size(K),Size(F),
                 IdGroup(G)]);
      od;
    od;
  od;
  return Set(out);
end;;
for i in [471,475,560] do Print(i,"\n"); for x in Diag(SmallGroup(128,i)) do Print("  ",x,"\n"); od; od;
Print("DONE vdiag\n");
QUIT;
