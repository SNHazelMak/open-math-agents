# Controls for local implications, not a witness search. GAP 4.16.1.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
EEQuotients:=function(n)
 local i,Q,A,B,k,stat,m,t,alt,dt,Ns,As,Bs,v,y,cnt,d;
 stat:=[];
 cnt:=[0,0,0];
 for i in [1..NumberSmallGroups(n)] do
  Q:=SmallGroup(n,i);
  if Exponent(Q)<4 then continue;fi;
  Ns:=NormalSubgroups(Q);
  As:=Filtered(Ns,A->Index(Q,A)=4 and IsCyclic(Q/A));
  Bs:=Filtered(Ns,B->Size(B)=4 and IsElementaryAbelian(B));
  for B in Bs do
   v:=NaturalHomomorphismByNormalSubgroup(Q,B);
   for A in As do
    if Index(B,Intersection(B,A))<>2 or IdGroup(A)<>IdGroup(Image(v)) then continue;fi;
    alt:=Index(Intersection(B,FrattiniSubgroup(Q)),Intersection(B,FrattiniSubgroup(A)));
    dt:=Size(Intersection(B,FrattiniSubgroup(A)));
    Assert(0,alt*dt=Index(FrattiniSubgroup(Q),FrattiniSubgroup(A)) and alt*dt>=2);
    k:=[Index(Q,Centralizer(Q,B)),dt,alt,Size(Intersection(B,FrattiniSubgroup(Q),A)),IsCyclic(A)];
    Add(stat,k);
    cnt[1]:=cnt[1]+1;
    if IsCyclic(A) then
     cnt[2]:=cnt[2]+1;
     d:=First(AsList(A),a->Order(a)=Size(A));
     y:=d^(Size(A)/4);
     Assert(0,Order(y^2)=2 and y^2 in B and Order(Image(v,y))=2);
     Assert(0,Image(v,y) in Agemo(Image(v),2,LogInt(Size(A),2)-1));
    fi;
    if not IsSubset(FrattiniSubgroup(A),Intersection(A,B)) then
     cnt[3]:=cnt[3]+1;
     Assert(0,IsSubset(Centre(Q),B));
    fi;
   od;
  od;
 od;
 Print(n," [quotients,cyclic,split-line] ",cnt,"\n");
end;;

EEAction:=function(B,g,st)
 local V,T,idx,steps,D,I,i,L;
 V:=Subgroup(B,Set(AsList(B),b->Comm(b,g)));
 if Size(V)=1 then return;fi;
 I:=ClosureGroup(Agemo(B,2,1),V);
 T:=Subgroup(B,Set(AsList(B),b->Comm(b,g^2)));
 D:=Subgroup(B,Set(AsList(I),b->Comm(b,g)));
 Assert(0,IsSubset(D,T));
 if Size(T)>1 then
  st[1]:=st[1]+1;
  if I<>B and Size(T)>=4 then st[2]:=st[2]+1;fi;
 fi;
 steps:=[V];
 while Size(T)>1 do
  Assert(0,Set(AsList(V),b->b*b^g)=Set(AsList(T)));
  Add(steps,T); V:=T;g:=g^2;
  T:=Subgroup(B,Set(AsList(B),b->Comm(b,g^2)));
 od;
 idx:=Length(steps);
 if idx<2 or Size(V)<4 then return;fi;
 st[3]:=st[3]+1;
 Assert(0,not IsCyclic(V));
 for i in [1..idx-1] do
  L:=Index(steps[i],steps[i+1]);
  Assert(0,L>=2 and (i=1 or L>=4));
 od;
 Assert(0,Size(steps[1])>=2^(2*idx-1));
 if idx=2 and Size(steps[1])=8 then st[4]:=st[4]+1;fi;
 if idx>2 then st[5]:=st[5]+1;fi;
end;;
EEActs:=function()
 local n,i,G,B,C,r,s,g,st;
 st:=[0,0,0,0,0];
 for n in [16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if (n=64 and i mod 5<>0) or (n=128 and i mod 163<>0) then continue;fi;
   G:=SmallGroup(n,i);
   for B in Filtered(NormalSubgroups(G),b->Size(b)>=4 and IsAbelian(b)) do
    C:=Centralizer(G,B);
    if Index(G,C)<4 then continue;fi;
    for g in RightTransversal(G,C) do EEAction(B,g,st);od;
   od;
  od;
 od;
 # A single length-four block attains the bound exactly.
 for n in [4,7,8] do
  r:=[];
  for i in [2..n+1] do
   s:=IdentityMat(n+1,GF(2));s[1][i]:=One(GF(2));Add(r,s);
  od;
  B:=Group(r);
  g:=IdentityMat(n+1,GF(2));
  for i in [2..n] do g[i][i+1]:=One(GF(2));od;
  EEAction(B,g,st);
 od;
 Print("[nonzero squares, proper I + large square, norm controls, tight k=2, k>=3] ",st,"\n");
end;;
EEActs();
for n in [16,32] do EEQuotients(n); od;
QUIT;
