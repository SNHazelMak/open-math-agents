SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckR6:=function(ok,msg) if not ok then Error(msg); fi; end;;
sq6:=G->FrattiniSubgroup(G);;
ct:=[];;ind6:=[];;
test6:=function(P,M,N)
local H,F,X,D,R,T,t,V,c,a,b,G,L,A,S,U,k,idx;
  H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); X:=DerivedSubgroup(P);
  D:=Intersection(M,N); R:=ClosureGroup(H,F); T:=sq6(H);
  t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
  V:=List(RightCosets(M,D),Representative); c:=u->Comm(u,t);
  CheckR6(Index(P,D)=16 and IsSubset(R,CommutatorSubgroup(D,P)) and IsSubset(R,CommutatorSubgroup(X,P)),"I1");
  CheckR6(Length(Set(List(V,x->RightCoset(R,c(x)))))=Index(X,R),"onto");
  for a in V do for b in V do
    CheckR6(c(a*b)/(c(a)*c(b)) in R and c(a)^2 in R,"linear");
  od;od;
  for a in Filtered(V,x->not x in D) do
    G:=ClosureGroup(N,a); A:=DerivedSubgroup(G);
    CheckR6(IsSubset(A,ClosureGroup(F,c(a))) and IsSubset(ClosureGroup(R,c(a)),A),"I2");
    for L in MaximalSubgroups(G) do
      CheckR6(IsSubset(L,D)=IsSubset(R,DerivedSubgroup(L)) or c(a) in R,"maximal preimage");
      if RankPGroup(G)=2 then CheckR6(IsSubset(L,D),"rank two"); fi;
    od;
  od;
  if RankPGroup(H)<>2 or RankPGroup(F)<>2 then return;fi;
  ct[3]:=ct[3]+1;
  if T<>sq6(F) then return;fi;
  ct[4]:=ct[4]+1;
  CheckR6(IsNormal(P,T) and IsSubset(T,CommutatorSubgroup(X,R)) and sq6(R)=T,"Lemma 1");
  for a in V do
    for k in GeneratorsOfGroup(D) do CheckR6(c(a*k)^2/c(a)^2 in T,"lift");od;
    for b in V do CheckR6(c(a*b)^2/(c(a)^2*c(b)^2*Comm(c(b),c(a))) in T,"quadratic");od;
  od;
  idx:=[];
  for a in Filtered(V,x->not x in D) do
    G:=ClosureGroup(N,a); A:=DerivedSubgroup(G); S:=sq6(A); U:=CommutatorSubgroup(A,G);
    Add(idx,Index(S,T));
    CheckR6(S=ClosureGroup(T,c(a)^2) and Index(S,T)<=2 and IsSubset(T,DerivedSubgroup(A)) and IsSubset(R,U) and IsSubset(T,sq6(U)),"Lemma 2");
    if RankPGroup(G)=2 then CheckR6(ForAll(MaximalSubgroups(G),L->IsSubset(T,sq6(DerivedSubgroup(L)))),"Theorem 5");fi;
    if Size(T)=2 and Size(S)=4 then
       CheckR6(not IsCyclic(S) or sq6(S)=T,"6a");
       CheckR6(IsSubset(Centre(G),S) or Intersection(S,Centre(G))=T,"6b");
       CheckR6(IsAbelian(A) or DerivedSubgroup(A)=T,"6c");
       CheckR6(IsTrivial(sq6(U)) or sq6(U)=T,"6d");
    fi;
  od;
  if Minimum(idx)=2 then CheckR6(Index(X,R)=4,"4.2");fi;
  Add(ind6,[Size(T),SortedList(idx)]);
end;;
run6:=function(n,ids,cut)
  local i,P,A,j,L,ms,ns,M,N,f,started,bs,map;
  started:=Runtime();ct:=[0,0,0,0]; ind6:=[];
  for i in ids do
    if Runtime()-started>cut then Print("bound at ",i,"\n");break;fi;
    P:=SmallGroup(n,i); bs:=AbelianInvariants(P);
    if Length(bs)<3 or Maximum(bs)<4 then continue;fi;
    if n>=128 and Size(DerivedSubgroup(P))<8 then continue;fi;
    ct[1]:=ct[1]+1;
    map:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P)); A:=Image(map);
    ms:=[];ns:=[];f:=FrattiniSubgroup(A);
    for j in MaximalSubgroups(A) do for L in MaximalSubgroups(j) do
      if IsSubset(L,f) then AddSet(ns,L);else Add(ms,L);fi;
    od;od;
    for M in ms do for N in ns do
      if ClosureGroup(M,N)=A then
        if n>=128 and (RankPGroup(DerivedSubgroup(PreImage(map,M)))<>2 or RankPGroup(DerivedSubgroup(PreImage(map,N)))<>2) then continue;fi;
        ct[2]:=ct[2]+1;
        test6(P,PreImage(map,M),PreImage(map,N));
      fi;
    od;od;
  od;
  Print("n=",n," last=",i," stats=",ct," idx=",Collected(ind6)," ms=",Runtime()-started,"\n");
end;;
for n6 in [16,32,64,128,256] do
  if n6<=32 or n6=128 then ids6:=[1..NrSmallGroups(n6)];
  elif n6=64 then ids6:=Filtered([1..NrSmallGroups(n6)],i->i mod 7=1);
  else ids6:=Concatenation([1..120],Filtered([121..NrSmallGroups(n6)],i->i mod 80=0));fi;
  run6(n6,ids6,65000);
od;
for i6 in [3,4] do
  B6:=AutomorphismGroup(SmallGroup(8,i6)); Print("order8 ",i6," aut=",Size(B6)," Sylow2 derived=",Size(DerivedSubgroup(SylowSubgroup(B6,2))),"\n");
od;
QUIT;
