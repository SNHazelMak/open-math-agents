LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
FBS:=X->Omega(Centre(X),2,1);;
FInv:=X->Number(Elements(X),x->x^2=One(X));;
FInit:=function()
 return rec(visited:=0, considered:=0, case2:=0, counts:=[0,0,0,0], badR2:=0,
    distinct:=0, central:=0, escapes:=0, small:=0, FFeq:=0);
end;;
FData:=function(P,M,N)
 local D,t,a,b,C,G,m,H;
 D:=Intersection(M,N);
 t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
 a:=First(GeneratorsOfGroup(M),x->not x in D);
 H:=ClosureGroup(D,a);
 b:=First(GeneratorsOfGroup(M),x->not x in H);
 m:=[a,b,a*b]; C:=List(m,x->ClosureGroup(D,t*x)); G:=List(m,x->ClosureGroup(N,x));
 return rec(D:=D,t:=t,m:=m,C:=C,G:=G);
end;;
FCheck:=function(P,id,M,N,s)
 local q,T,C,G,good,k,v,bad,U,W,R,S,D,j,cp,E;
 s.case2:=s.case2+1;
 q:=FData(P,M,N); D:=q.D;
 C:=List(q.C,x->IdGroup(x)[2]); G:=List(q.G,x->IdGroup(x)[2]); T:=IdGroup(M)[2];
 good:=Positions(C,T); k:=Length(good); s.counts[k+1]:=s.counts[k+1]+1;
 bad:=k=1 and Number(G,x->x=G[good[1]])>1;
 if bad then s.badR2:=s.badR2+1; fi;
 if Length(Set(G))=3 then s.distinct:=s.distinct+1; fi;
 if (k mod 2=0 and s.counts[k+1]<=4) or (bad and s.badR2<=4) then
   Print("FAIL ",[Size(P),id]," rank ",Length(AbelianInvariants(P))," M ",T," C ",C," G ",G,
    " Mgens ",List(GeneratorsOfGroup(M),x->ExponentsOfPcElement(Pcgs(P),x)),
    " Ngens ",List(GeneratorsOfGroup(N),x->ExponentsOfPcElement(Pcgs(P),x)),"\n");
 fi;
 if k=3 and Length(Set(q.G,FInv))=1 then s.FFeq:=s.FFeq+1; fi;
 if IsAbelian(N) then return; fi;
 U:=FBS(M); W:=FBS(N); R:=FBS(P); S:=FBS(D);
 if not (IsSubgroup(D,U) and IsSubgroup(D,W) and IsSubgroup(D,R)) then return; fi;
 s.central:=s.central+1;
 if Size(W)<>2*Size(R) or Size(S)<>2*Size(U) or ForAny(q.G,g->Size(Intersection(W,Centre(g)))<>Size(R)) then return; fi;
 s.small:=s.small+1;
 cp:=Centralizer(P,D);
 E:=Filtered(Elements(Intersection(N,cp)),x->x^2=One(P) and not x in D);
 if E<>[] then s.escapes:=s.escapes+1; fi;
 if IsSubgroup(N,cp) and E=[] then Assert(0,k<=1);fi;
end;;
FParent:=function(P,id,s)
 local A,Ms,ids,t,r,N,M,j;
 s.visited:=s.visited+1;
 A:=AbelianInvariants(P);
 if Length(A)<3 or Maximum(A)<4 then return; fi;
 s.considered:=s.considered+1;
 Ms:=EvKernelsToC4(P); ids:=List(Ms,IdGroup); t:=EvTriples(P);
 for r in t[2] do
  N:=r[1];
  for j in Positions(ids,IdGroup(N)) do
   M:=Ms[j];
   if ForAny(GeneratorsOfGroup(N),x->not x^2 in M) then FCheck(P,id,M,N,s); fi;
  od;
 od;
end;;
FRun:=function(n,ids,f)
 local i,s,t,P;
 s:=FInit(); t:=Runtime();
 for i in ids do
  if Runtime()-t>480000 then Print("CAP at ",i,"\n");break;fi;
  P:=SmallGroup(n,i);
  if f(P) then FParent(P,i,s);fi;
  if s.visited>0 and s.visited mod 500=0 and f(P) then Print("progress ",n," ",i," ",s.visited," ",s.counts," ",Runtime()-t,"\n");fi;
 od;
 Print("RESULT ",n," ms ",Runtime()-t," ",s,"\n");
end;;
FF256:=function(lo,hi,f)
 local i,l,ids,a;
 ids:=[];
 for i in [0,1] do
  for l in SplitString(StringFile(Concatenation("search/out/pair_8_w",String(i),".txt")),"\n") do
   if StartsWith(l,"PAIR") then
    a:=Int(SplitString(l," ")[3]);if a>=lo and a<=hi then AddSet(ids,a);fi;
   fi;
  od;
 od;
 FRun(256,ids,f);
end;;
ArchiveRun:=function(n,ids)
 Print("archive ",n," parents ",Length(ids),"\n");
 FRun(n,ids,P->Size(DerivedSubgroup(P))>=32 and NilpotencyClassOfGroup(P)>=3);
end;;
