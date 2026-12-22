SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Sig:=function(X)
 local d,Ks,C4s,out,K;
 d:=RankPGroup(X);
 Ks:=Filtered(NormalSubgroups(X),K->Index(X,K)=2);
 C4s:=Filtered(NormalSubgroups(X),L->Index(X,L)=4 and IsCyclic(X/L));
 out:=List(Ks,K->[ForAny(C4s,L->IsSubset(K,L)),2*d-1-RankPGroup(K)]);
 return Collected(out);
end;;
P:=SmallGroup(256,27168);; Ms:=EvKernelsToC4(P);; tt:=EvTriples(P);; cnt:=0;;
for tr in tt[2] do
 N:=tr[1]; G:=tt[1]{tr[2]};
 ms:=Filtered(Ms,M->ClosureGroup(M,N)=P and IdGroup(M)=IdGroup(N));
 if ms=[] or IsAbelian(N) then continue; fi;
 faith:=ForAll(G,X->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(N,X)));
 Print("N ",IdGroup(N)," #M ",Length(ms)," iso ",List(ms,M->IsomorphismGroups(M,N)<>fail)," faithful ",faith," Gab ",List(G,AbelianInvariants)," Gid ",List(G,IdGroup),"\n");
 Print("  P/N ",IdGroup(P/N)," P/M ",List(ms,M->IdGroup(P/M))," N nonabelian ",not IsAbelian(N),"\n");
 Print("  indep sigs equal ",Length(Set(G,Sig))=1," ",List(G,Sig),"\n");
 cnt:=cnt+1;
od;
Print("configs ",cnt,"\n");
QUIT;
