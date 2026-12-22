## Referee: independent re-derivation of the H4 parent certificate (|N/N'| >= 32).
## Independent of bases.g/coho.g/cert.g: markings via GQuotients, universal elementary
## central extension via the p-covering presentation F/[R,F]R^2 (no TwoCohomology),
## subspaces handled as subgroups of A (coordinate free).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RefUniv:=function(Q)
 local gens,iso,fp,F,rels,x,newrels,G,epi,E,onto,A,h;
 gens:=MinimalGeneratingSet(Q);
 iso:=IsomorphismFpGroupByGenerators(Q,gens);
 fp:=Range(iso); F:=FreeGroupOfFpGroup(fp); rels:=RelatorsOfFpGroup(fp);
 newrels:=[];
 for x in rels do
  Add(newrels,x^2);
  Append(newrels,List(GeneratorsOfGroup(F),g->Comm(x,g)));
 od;
 G:=F/newrels;
 epi:=EpimorphismPGroup(G,2,NilpotencyClassOfGroup(Q)+1);
 E:=Image(epi);
 onto:=GroupHomomorphismByImages(E,Q,List(GeneratorsOfGroup(G),g->Image(epi,g)),gens);
 A:=Kernel(onto);
 h:=Length(gens)+Length(Filtered(AbelianInvariantsMultiplier(Q),k->k mod 2=0));
 Assert(0,IsElementaryAbelian(A) and Size(A)=2^h and IsSubgroup(Centre(E),A));
 return rec(E:=E,onto:=onto,A:=A,h:=h);
end;;
RefR:=function(Y) local d; d:=DerivedSubgroup(Y);
 return ClosureGroup(FrattiniSubgroup(d),CommutatorSubgroup(d,Y)); end;;
RefLayer:=function(e,U)
 local Y,T;
 Y:=PreImage(e.onto,U); T:=DerivedSubgroup(Y);
 return List([T,RefR(Y),FrattiniSubgroup(T)],W->[Size(Image(e.onto,W)),Intersection(e.A,W)]);
end;;
RefMarkings:=function(Q)
 local n,Ms,Ns,out,M,N,F,H,r,b,G,ab;
 n:=Size(Q);
 Ms:=List(GQuotients(Q,CyclicGroup(4)),Kernel);
 Ns:=List(GQuotients(Q,ElementaryAbelianGroup(4)),Kernel);
 out:=[];
 for N in Ns do
  F:=DerivedSubgroup(N); r:=Size(F); b:=Size(N)/r;
  if b>16 then continue; fi;
  G:=Filtered(MaximalSubgroups(Q),g->IsSubgroup(g,N));
  Assert(0,Length(G)=3);
  ab:=Set(G,AbelianInvariants);
  if Length(ab)<>1 then continue; fi;
  for M in Ms do
   if AbelianInvariants(M)<>AbelianInvariants(N) then continue; fi;
   if Size(ClosureGroup(M,N))<>n then continue; fi;
   H:=DerivedSubgroup(M);
   if Size(Intersection(H,F))<>1 then continue; fi;
   Add(out,[M,N,G]);
  od;
 od;
 return out;
end;;
RefClassify:=function(e,mk)
 local M,N,G,lay,stem,full,ids,rr,a,b,c,s,v,vs,sub;
 M:=mk[1];N:=mk[2];G:=mk[3];
 ids:=List(Concatenation([M,N],G),IdGroup);
 if ids[1]=ids[2] and Length(Set(ids{[3..5]}))=1 then return "J=1 WITNESS?"; fi;
 lay:=List(Concatenation([M,N],G),U->RefLayer(e,U));
 stem:=[lay[1][1][2],lay[2][1][2]];
 if ForAny(stem,s->Size(s)=1) then return "no stem"; fi;
 full:=S->ForAny(stem,s->IsSubgroup(S,s));
 if ForAll(lay,x->x[3][1]=1) and ForAny(lay{[1,2]},x->full(x[3][2])) then return "derived squares"; fi;
 if Length(Set(ids{[3..5]}))>1 and ForAll(lay{[3..5]},x->x[2][1]=1) and ForAny(lay{[3..5]},x->full(x[2][2])) then return "all R"; fi;
 rr:=List(lay{[3..5]},x->x[2]);
 if Number(rr,x->x[1]=1 and full(x[2]))=1 and Number(rr,x->x[1]>1)=2 then
  a:=Filtered(rr,x->x[1]>1); b:=a[1][2]; c:=a[2][2];
  for s in stem do
   if Size(s)=4 and IsSubgroup(ClosureGroup(b,c),s) then
    for v in Filtered(Elements(s),x->x<>One(s)) do
     if v in b and v in c then return "two proper images"; fi;
    od;
   fi;
  od;
 fi;
 return "unresolved";
end;;
RefRun:=function()
 local n,i,Q,ab,mks,e,tot,ids,res,t0;
 tot:=[]; ids:=[]; t0:=Runtime();
 for n in [16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   Q:=SmallGroup(n,i); ab:=AbelianInvariants(Q);
   if IsAbelian(Q) or Length(ab)<3 or Maximum(ab)<4 then continue; fi;
   mks:=RefMarkings(Q);
   if mks=[] then continue; fi;
   e:=RefUniv(Q);
   res:=List(mks,m->RefClassify(e,m));
   Add(ids,[n,i,Length(mks)]);
   Print("Q ",[n,i]," h=",e.h," ",Collected(res),"\n");
   Append(tot,res);
  od;
  Print("order ",n," done, cumulative markings ",Length(tot)," ms ",Runtime()-t0,"\n");
 od;
 Print("TOTAL ",Length(tot)," groups ",Length(ids)," ",Collected(tot),"\n");
end;;
RefRun();
QUIT;
