SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
Read("../../evolve/evaluate.g");;
Probe:=function(name)
 local P,M,N,v,G,T,Ms,tr,D,c,W,R,t,V,q,b,gs,stats,A,ids;
 Read(Concatenation("../../evolve/cands/",name,".g"));
 P:=Candidate(); T:=EvTriples(P); Ms:=EvKernelsToC4(P);
 for tr in T[2] do
   N:=tr[1];
   if IsAbelian(N) then continue; fi;
   for M in Ms do
     if ClosureGroup(M,N)<>P or EvInv(M)<>EvInv(N) then continue; fi;
     D:=Intersection(M,N); c:=Centralizer(M,D); G:=List(tr[2],i->T[1][i]);
     W:=ClosureGroup(Agemo(D,2,1),DerivedSubgroup(M));
     R:=ClosureGroup(DerivedSubgroup(M),DerivedSubgroup(N));
     t:=First(GeneratorsOfGroup(N),z->not z^2 in D);
     V:=List(G,g->First(Elements(Intersection(M,g)),z->not z in D));
     q:=List(V,z->z^2 in W); b:=List(V,z->Comm(z,t) in R);
     Print(name," |c|=",Index(ClosureGroup(D,c),D)," marked line=",PositionProperty(G,g->IsSubset(g,c))," q-zero=",q," b-zero=",b,"\n");
     Print("order counts=",List(G,g->Collected(List(Elements(g),Order)))," Phi-ab=",List(G,g->AbelianInvariants(FrattiniSubgroup(g))),"\n");
     Print("M' and N' abelian? ",List([M,N],g->IsAbelian(DerivedSubgroup(g))),"\n");
     return;
   od;
 od;
end;;
for name in ["g9_A1","g9_B1","g10_B2","g10_A1"] do Probe(name); od;
QUIT;
