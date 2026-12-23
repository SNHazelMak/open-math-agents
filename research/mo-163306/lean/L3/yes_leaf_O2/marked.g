# Run from this directory in GAP, with evolve/evaluate.g already read.
SizeScreen([4000,24]);;

O2L3Top:=function(T,X)
 local pi,H,B,J,r;
 pi:=NaturalHomomorphismByNormalSubgroup(X,T); H:=T;
 for B in AllSubgroups(Image(pi)) do
  J:=PreImage(pi,B); r:=Index(T,Centralizer(T,J));
  Assert(0,r>=Size(B));
  if r=Size(B) then H:=ClosureGroup(H,J); fi;
 od;
 return H;
end;;

O2L3Check:=function(i)
 local P,g,m,x,t,T,D,M,N,B,F,H,G,R,W,I,J,f,imgs,delta,sm,sg,ii,k;
 Read(Concatenation("cand_",String(i),".g"));
 P:=ValueGlobal("Candidate")();g:=Pcgs(P);
 k:=4; if i in [4..7] then k:=5; fi;
 m:=g[1];x:=g[2];t:=g[k];
 T:=Subgroup(P,g{[k+2..Length(g)]});
 D:=ClosureGroup(T,Subgroup(P,g{[3..k-1]}));M:=ClosureGroup(D,Subgroup(P,[m,x]));N:=ClosureGroup(D,t);
 G:=List([m,x,m*x],s->ClosureGroup(N,s));
 Print("candidate ",i," order ",Size(P)," ab ",AbelianInvariants(P),"\n");
 Assert(0,IsElementaryAbelian(T) and IsAbelian(P/T) and IsNormal(P,N) and IsNormal(P,M));
 Assert(0,Size(P/M)=4 and IsCyclic(P/M) and Size(P/N)=4 and IsElementaryAbelian(P/N));
 Assert(0,Intersection(M,N)=D and ClosureGroup(M,N)=P);
 B:=O2L3Top(T,M); F:=O2L3Top(T,N); H:=O2L3Top(T,P);
 Assert(0,O2L3Top(T,D)=T and ForAll(G,L->O2L3Top(T,L)=Intersection(H,L)));
 Assert(0,Index(H,B)=4 and Index(H,F)=4 and ClosureGroup(H,N)=P);
 R:=Omega(Centre(P),2,1);W:=Omega(Centre(N),2,1);
 Print("CD indices (q, [H:B],[H:F],[P:H],[P:HM],[P:HN]) ",
       [Index(B,T),Index(H,B),Index(H,F),Index(P,H),Index(P,ClosureGroup(H,M)),Index(P,ClosureGroup(H,N))],
       " W/R ",Index(W,R)," line indices ",List(G,L->Index(W,Centralizer(W,L))),"\n");
 Assert(0,IsSubset(D,W) and not IsSubset(D,B) and not IsSubset(N,H) and ClosureGroup(H,M)<>P);
 Assert(0,Index(W,R)=4 and ForAll(G,L->Index(W,Centralizer(W,L))=2));
 imgs:=[6,3,4,9,5,10,12,11,7,8,14,15,13];
 if i=2 then imgs:=[6,3,4,9,5,10,12,11,8,15,14,16,13,7]; fi;
 if i in [3,8] then imgs:=[6,3,4,9,5,10,11,12,7,8,14,13]; fi;
 if i=4 then imgs:=[7,3,4,5,10,6,11,12,13,14,15,8,9,17,18,16]; fi;
 if i=5 then imgs:=[3,8,4,5,11,12,7,6,13,14,10,9,16,15,18,17]; fi;
 if i in [6,7] then imgs:=[3,8,4,5,11,12,7,6,13,14,10,9,15,17,16]; fi;
 f:=GroupHomomorphismByImages(M,N,g{Concatenation([1..k-1],[k+2..Length(g)])},g{imgs});
 Assert(0,f<>fail and IsBijective(f));
 Print("alpha verified. kernel order, derived order, class, centralizer, faithful ",
       [Size(N),Size(DerivedSubgroup(N)),NilpotencyClassOfGroup(N),
        Centralizer(P,N)=Centre(N),ForAll(G,L->DerivedSubgroup(L)<>DerivedSubgroup(N))],"\n");
 I:=EvInv(N);J:=List(G,EvInv);
 Print("pairwise matches ",List(Combinations([1..3],2),p->EvMatch(J[p[1]],J[p[2]])),
       " distinct derived subgroups ",Length(Set(List(G,DerivedSubgroup))),"\n");
 Print("M' = N' ",DerivedSubgroup(M)=DerivedSubgroup(N),
       " |intersection| ",Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N))),
       " order of involution span mod D ",Index(ClosureGroup(D,Omega(P,2,1)),D),"\n");
 sm:=EvMatch(EvInv(M),I);sg:=Sum(Combinations([1..3],2),p->EvMatch(J[p[1]],J[p[2]]))/3;
 Print("marked score ",Float(10+45*(sm+sg))," kernel ab ",I[2],"\n");
 for ii in [1..14] do
  delta:=List(J,k->k[ii]);
  if Length(Set(delta))>1 and ii<14 then Print(ii,": ",delta,"\n"); fi;
 od;
 Print("B_i derived ", List(G,L->Size(DerivedSubgroup(Intersection(H,L)))),
       " involutions outside N ",List(G,L->Number(L,s->Order(s)=2)-Number(N,s->Order(s)=2)),"\n");
 if sg=1 then Print("G isomorphisms ",List([2,3],j->EvIso(G[1],G[j])),"\n"); fi;
end;;
