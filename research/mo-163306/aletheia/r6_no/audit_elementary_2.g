SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckE:=function(ok,label) if not ok then Error(label);fi;end;;
ActionE:=function()
  local A,S,subs,B,cases,h,k,U,els,fixed,image,z,vect,i,j,q,r,s,stats,lin,types,F;
  A:=AbelianGroup([2,2,2]); S:=SylowSubgroup(AutomorphismGroup(A),2);
  subs:=Filtered(AllSubgroups(S),B->IsAbelian(B) and Size(B)>1);
  cases:=[];
  for B in subs do
    fixed:=Filtered(Elements(A),h->ForAll(Elements(B),z->Image(z,h)=h));
    image:=Group(Concatenation(List(Elements(A),h->List(Elements(B),z->Image(z,h)/h))));
    Add(cases,[Size(B),Exponent(B),Length(fixed),Size(image)]);
    for U in Filtered(AllSubgroups(A),U->Size(U)>1 and Size(U)<8) do
      if ForAny(Elements(B),z->Image(z,U)<>U) then continue;fi;
      if Length(fixed)=2 then CheckE(IsSubset(U,Group(fixed)),"unique fixed line");fi;
      if Size(image)=4 and Length(fixed)=4 then CheckE(IsSubset(image,U),"common kernel plane");fi;
    od;
  od;
  Print("abelian images [size,exp,fixed,commutator] ",Collected(cases),"\n");
  F:=GF(2); vect:=Elements(F^2);
  lin:=List(Cartesian(vect,vect),p->[p[1],p[2],p[1]+p[2]]);
  stats:=[];
  for q in lin do for r in lin do
    if RankMat(r)>1 then continue;fi;
    types:=List([1..3],i->Number([q[i],r[i]],z->not IsZero(z)));
    if Length(Set(types))=1 then
      Add(stats,[RankMat(q),RankMat(r)]);
      CheckE(IsZero(r) and (IsZero(q) or RankMat(q)=2),"uniform support");
    fi;
  od;od;
  Print("constant support pairs by ranks: ",Collected(stats),"\n");
end;;
ActionE();;
GroupE:=function(Y)
  local H,W,T,K,gs,a,b,c,h,f,l,r,els;
  H:=DerivedSubgroup(Y);
  if not (Size(H)=8 and IsElementaryAbelian(H)) then return 0;fi;
  W:=Intersection(H,Centre(Y)); T:=CommutatorSubgroup(H,Y); K:=Centralizer(Y,H);
  if Size(T)=1 then return 1;fi;
  gs:=GeneratorsOfGroup(Y); els:=Elements(Y);
  if Size(W)=2 and Size(T)=4 then
    CheckE(CommutatorSubgroup(T,Y)=W and Index(Y,K)=4 and IsCyclic(Y/K),"cyclic four");
    return 2;
  fi;
  CheckE(IsSubset(W,T) and IsElementaryAbelian(Y/K),"class three action");
  if Size(W)=2 then
    CheckE(T=W and Index(Y,K)=4,"common image");
    CheckE(Index(Y,Group(Filtered(els,a->ForAll(Elements(H),h->Comm(h,a) in TrivialSubgroup(H)))))=4,"rank two");
    return 3;
  fi;
  CheckE(Size(W)=4 and Size(T)=Index(Y,K),"transvections");
  h:=First(Elements(H),z->not z in W);
  l:=a->Comm(h,a);
  f:=function(a,b) if Comm(a,b) in W then return 0;fi; return 1;end;
  r:=Group(Filtered(els,a->ForAll(gs,b->f(a,b)=0)));
  CheckE(Index(Y,r)=4 and IsSubset(K,r),"rank two quotient");
  if Size(T)=4 then CheckE(K=r,"radical equals centralizer");fi;
  for a in gs do for b in gs do
    CheckE(Comm(a^2,b)=l(a)^f(a,b),"square obstruction");
    for c in gs do CheckE(l(a)^f(b,c)*l(b)^f(c,a)*l(c)^f(a,b)=One(Y),"Jacobi");od;
  od;od;
  for a in Filtered(els,a->not a in K) do
    if Size(T)=2 then CheckE(ForAny(GeneratorsOfGroup(K),z->f(a,z)=1),"fixed complement");
    else CheckE(ForAll(gs,z->(f(a,z)=1)=(l(z)<>One(Y) and l(z)<>l(a))),"independent complement");fi;
  od;
  if Size(T)=4 then return 4;fi;return 5;
end;;
SampleE:=function(n,ids)
  local i,Y,stats,start;
  stats:=[]; start:=Runtime();
  for i in ids do
    if Runtime()-start>27000 then Print("guard before ",i,"\n");break;fi;
    Y:=SmallGroup(n,i); Add(stats,GroupE(Y));
  od;
  Print("order ",n," #groups=",Length(stats)," types=",Collected(stats)," ms=",Runtime()-start,"\n");
end;;
for nE in [16,32,64,128,256] do
  if nE<=128 then idsE:=[1..NrSmallGroups(nE)];
  else idsE:=Filtered([1..NrSmallGroups(nE)],i->i mod 19=1);fi;
  SampleE(nE,idsE);
od;
Print("small action checks done\n");
QUIT;
