SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
autoCount:=0;; stats:=[];; sample:=0;;
Check := function(ok) if not ok then Error("assertion failed"); fi; end;;
CheckPair := function(P,M,N,G,eq)
 local D,C,W,R,V,t,x,y,q,b,kq,kb,idx,ids,k,gens,a,im,g,cent,u,h,acts,H,j;
 D:=Intersection(M,N);
 C:=Centralizer(M,D);
 W:=ClosureGroup(Agemo(D,2,1),DerivedSubgroup(M));
 R:=ClosureGroup(DerivedSubgroup(M),DerivedSubgroup(N));
 Check(IsSubset(R,CommutatorSubgroup(D,P)));
 Check(IsNormal(P,C) and IsNormal(P,W) and IsNormal(P,R));
 Check(IsSubset(D,W) and IsSubset(W,FrattiniSubgroup(D)) and IsSubset(W,DerivedSubgroup(M)));
 Check(IsSubset(R,CommutatorSubgroup(DerivedSubgroup(P),P)));
 V:=List(RightCosets(M,D),Representative);
 t:=First(GeneratorsOfGroup(N),g->not g^2 in D);
 q:=x->x^2; b:=x->Comm(x,t);
 for x in V do
   Check(q(x) in D and b(x)^2 in R);
   for y in V do
     Check(q(x*y)/(q(x)*q(y)) in W and b(x*y)/(b(x)*b(y)) in R);
   od;
   for y in GeneratorsOfGroup(D) do
     Check(q(x*y)/q(x) in W and b(x*y)/b(x) in R);
     Check(Comm(x,t^-1*y)/b(x) in R and Comm(x,t*y)/b(x) in R);
   od;
 od;
 Check(Length(Set(List(V,x->RightCoset(R,b(x)))))=Index(DerivedSubgroup(P),R));
 kq:=ClosureGroup(D,Filtered(V,x->q(x) in W));
 kb:=ClosureGroup(D,Filtered(V,x->b(x) in R));
 cent:=ClosureGroup(D,C);
 idx:=Index(cent,D);
 if idx=4 then
   Check(CommutatorSubgroup(D,M)=DerivedSubgroup(D) and IsSubset(Centre(M),Centre(D)));
   Check(IsSubset(Centre(D),CommutatorSubgroup(C,N)));
 fi;
 if autoCount<3 and Size(P)<=64 and RankPGroup(P)=3 and not IsAbelian(P) then
   H:=AutomorphismGroup(P);
   im:=function(U,f) return Image(f,U); end;
   acts:=Stabilizer(Stabilizer(H,M,im),N,im);
   for a in GeneratorsOfGroup(acts) do
     for u in [cent,kq,kb] do
       Check(Image(a,u)=u);
       if Index(u,D)=2 then
         g:=First(G,h->IsSubset(h,u)); Check(Image(a,g)=g);
       fi;
     od;
     for g in G do Check(Image(a,g)=ClosureGroup(N,Image(a,Intersection(g,M)))); od;
   od;
   autoCount:=autoCount+1;
   Print("aut-test ",IdGroup(P)," subspace sizes=",List([cent,kq,kb],x->Index(x,D))," stabilizer order=",Size(acts),"\n");
 fi;
 if not eq then return; fi;
 ids:=List(G,IdGroup);
 if idx=2 then
   k:=PositionProperty(G,g->IsSubset(g,C));
   if Number(ids,j->j=ids[k])>1 then
     Print("CONJECTURE FAILURE ",IdGroup(P),"  ",IdGroup(M)," ",ids," k=",k," M=",GeneratorsOfGroup(M)," N=",GeneratorsOfGroup(N),"\n");
   fi;
 fi;
 Add(stats,[idx,Length(Set(ids))]);
end;;
RunGroup := function(P)
 local Ab,Q,A,T,U,ns,ms,aa,G,id,M,N,i,j,S;
 Ab:=AbelianInvariants(P);
 if Length(Ab)<3 or Maximum(Ab)<4 then return; fi;
 Q:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
 A:=Image(Q);
 T:=MaximalSubgroups(A);
 ms:=[]; ns:=[];
 for i in [1..Length(T)] do
   for U in MaximalSubgroups(T[i]) do
     if IsSubset(U,FrattiniSubgroup(A)) then
       S:=Filtered([1..Length(T)],j->IsSubset(T[j],U));
       if S[1]=i then
         N:=PreImage(Q,U);
         Add(ns,[N,IdGroup(N),S]);
       fi;
     else
       M:=PreImage(Q,U);
       Add(ms,[M,IdGroup(M),i]);
     fi;
   od;
 od;
 for N in ns do
   for M in ms do
     if M[3] in N[3] then continue; fi;
     if N[2]<>M[2] and not (Size(P)<=32 or sample<10) then continue; fi;
     if N[2]<>M[2] then sample:=sample+1; fi;
     G:=List(N[3],j->PreImage(Q,T[j]));
     CheckPair(P,M[1],N[1],G,N[2]=M[2]);
   od;
 od;
end;;
start:=Runtime();;
for n in [16,32,64,128,256] do
  autoCount:=0; stats:=[]; sample:=0;
  if n<256 then indices:=[1..NumberSmallGroups(n)];
  else indices:=Concatenation([1..200],[250,300..56050]); fi;
  for i in indices do
    RunGroup(SmallGroup(n,i));
    if Runtime()-start>350000 then Print("budget reached n=",n," i=",i,"\n"); break; fi;
  od;
  Print("n=",n," through ",i," noniso sample=",sample," equal pairs=",Length(stats)," stats=",Collected(stats)," ms=",Runtime()-start,"\n");
  if Runtime()-start>350000 then break; fi;
od;
QUIT;
