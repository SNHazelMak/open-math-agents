SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
AssertV:=function(ok,msg) if not ok then Error(msg);fi;end;;
HyperplaneV:=function()
  local id,Y,F,T,V,G,N,U,S,A,v,r,sgs,pairs,L,vals,tgt,images,z,k,keep,elts,im,counts;
  id:=First([1..NrSmallGroups(64)],function(i)
    local B,H;
    B:=SmallGroup(64,i);H:=DerivedSubgroup(B);
    return Size(H)=8 and IsElementaryAbelian(H) and Size(CommutatorSubgroup(H,B))=2 and Index(B,Centralizer(B,H))=4;
  end);
  Y:=SmallGroup(64,id); V:=DihedralGroup(16); G:=DirectProduct(Y,V);
  N:=ClosureGroup(Image(Embedding(G,1)),Image(Embedding(G,2),First(Elements(V),z->Order(z)=8)));
  F:=DerivedSubgroup(N); A:=DerivedSubgroup(G); T:=CommutatorSubgroup(F,N); U:=CommutatorSubgroup(A,G);
  AssertV(Index(G,N)=2 and Size(T)=2 and Size(U)=4 and IsSubset(Centre(G),U) and CommutatorSubgroup(A,N)=T,"hyperplane premises");
  sgs:=GeneratorsOfGroup(A); keep:=[]; counts:=[];
  for L in MaximalSubgroups(U) do
    images:=Set(List(Elements(G),v->List(sgs,z->Comm(z,v) in L)));
    Add(counts,Length(images));
    if Length(images)<=2 then Add(keep,L); fi;
  od;
  AssertV(Length(keep)=1 and keep[1]=T,"rank selector");
  Print("hyperplane selector: Y id=",id," |G|=",Size(G)," ranks as image sizes=",SortedList(counts),"\n");
end;;
HyperplaneV();;
ProjV:=function(P,M,N,ct)
  local D,V,H,F,R,J,u,w,t,G,A,U,c,r,q,ef,pr;
  H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
  if not IsElementaryAbelian(H) or not IsElementaryAbelian(F) then return;fi;
  R:=ClosureGroup(H,F); J:=Intersection(H,F);
  if not IsSubset(J,CommutatorSubgroup(R,P)) then return;fi;
  D:=Intersection(M,N); V:=List(RightCosets(M,D),Representative);
  t:=First(GeneratorsOfGroup(N),z->not z^2 in D);
  c:=u->Comm(u,t); q:=u->Comm(c(u),u); r:=u->Comm(c(u),t);
  ct[1]:=ct[1]+1;
  for u in V do
    for w in V do
      AssertV(q(u*w)/(q(u)*q(w)) in J and r(u*w)/(r(u)*r(w)) in J,"linear");
    od;
    for w in GeneratorsOfGroup(D) do AssertV(q(u*w)/q(u) in J and r(u*w)/r(u) in J,"lift");od;
    if u in D then continue;fi;
    G:=ClosureGroup(N,u);A:=DerivedSubgroup(G);U:=CommutatorSubgroup(A,G);
    AssertV(q(u) in H and r(u) in F and c(u)^2*q(u) in F and ClosureGroup(J,[q(u),r(u)])=ClosureGroup(U,J),"projections");
    AssertV(Index(U,Intersection(U,J))=2^Number([q(u),r(u)],z->not z in J),"support");
    if not q(u) in J then ct[2]:=ct[2]+1;fi;
    if not r(u) in J then ct[3]:=ct[3]+1;fi;
    if not q(u) in J and not r(u) in J then ct[4]:=ct[4]+1;fi;
  od;
end;;
RunV:=function(n,ids)
  local i,P,A,U,B,ms,ns,f,M,N,map,ct,start,count;
  ct:=[0,0,0,0]; start:=Runtime();
  for i in ids do
    if Runtime()-start>12000 or ct[1]>150 then break;fi;
    P:=SmallGroup(n,i); B:=AbelianInvariants(P);
    if Length(B)<3 or Maximum(B)<4 then continue;fi;
    map:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));A:=Image(map);
    if Size(A)>32 then continue;fi;
    ms:=[];ns:=[];f:=FrattiniSubgroup(A);
    for U in MaximalSubgroups(A) do for B in MaximalSubgroups(U) do
      if IsSubset(B,f) then AddSet(ns,B);else Add(ms,B);fi;
    od;od;
    count:=0;
    for M in ms do for N in ns do
      if ClosureGroup(M,N)=A then
        ProjV(P,PreImage(map,M),PreImage(map,N),ct);
        count:=count+1;
        if count>=6 then break;fi;
      fi;
    od;if count>=6 then break;fi;od;
  od;
  Print("n=",n," pairs,nonzero q,r,both (per direction)=",ct," ms=",Runtime()-start,"\n");
end;;
for nV in [16,32,64,128,256] do
  if nV<=64 then idsV:=[1..NrSmallGroups(nV)];
  elif nV=128 then idsV:=Concatenation([850..867],[1..849]);
  else idsV:=Concatenation([13930..13960],Filtered([1..NrSmallGroups(nV)],i->i mod 125=1));fi;
  RunV(nV,idsV);
od;
Print("projection checks done\n");
QUIT;
