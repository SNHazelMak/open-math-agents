SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Case 4e: fixed classes over an involutory extension.
Blocks7:=function(n,cap)
  local P,X,R,W,E,t,S,b,c,start,id,st,g,A;
  start:=Runtime();st:=[0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue;fi;
    R:=Subgroup(P,Filtered(AsList(Centre(P)),g->g^2=One(P)));
    for X in MaximalSubgroups(P) do
      if not IsSubset(X,R) then continue;fi;
      t:=First(AsList(P),g->not g in X and g^2=One(P));
      if t=fail then continue;fi;
      W:=Subgroup(X,Filtered(AsList(Centre(X)),g->g^2=One(X)));
      E:=Filtered(AsList(X),g->g^2 in W and ForAll(GeneratorsOfGroup(X),h->Comm(g,h) in W));
      if not ForAll(E,g->ForAll(GeneratorsOfGroup(X),h->Comm(g,h) in R)) then continue;fi;
      st[1]:=st[1]+1;
      if W<>R then st[2]:=st[2]+1;fi;
      A:=Filtered(E,g->Comm(g,t) in W);
      if Length(A)<Length(E) then st[3]:=st[3]+1;fi;
      S:=Filtered(AsList(X),g->g^2 in R and ForAll(GeneratorsOfGroup(P),h->Comm(g,h) in R));
      Assert(0,Set(S)=Set(A));st[4]:=st[4]+Length(A);
    od;
  od;
  Print("fixed ",n," [sections, moving centre, moving classes, fixed elements] ",st,"\n");
end;;

Profiles7:=function()
  local A,B,C,V,L,deficits,k,st,c,b,p,T,U,counts,d,keys,co,i,j;
  V:=AsList(GF(2)^2);V:=Difference(V,[Zero(V[1])]);
  deficits:=Set([V[1],V[2],V[3],Zero(V[1])],t->List(V,v->IntFFE(v*t)));
  st:=[0,0,0,0];
  for A in deficits do for B in deficits do
    st[1]:=st[1]+1;
    if Length(Set(A+B))=1 then
      st[2]:=st[2]+1;Assert(0,A+B=[0,0,0]);
    fi;
  od;od;
  # Labels 1,2,3 are Z, with 1=z; 4 is outside. b,p give
  # visibility of the extra z class and of the singleton of N.
  for c in [2,3,4] do for b in Combinations([1..3]) do for p in Combinations([1..3]) do
    T:=[];
    for i in [1..3] do
      d:=[1,0,0,0];d[i]:=d[i]+1;
      if i in b then d[1]:=d[1]+1;fi;
      if i in p then d[c]:=d[c]+1;fi;
      Add(T,d);
    od;
    if Length(Set(T,SortedList))>1 then continue;fi;
    st[3]:=st[3]+1;
    # Reject a singleton u versus singleton w (the all-involutions
    # property differs), then match c in the two marked copies of N.
    if ForAny(T,d->d[1]=1) then continue;fi;
    if c=2 or c=3 then continue;fi;
    st[4]:=st[4]+1;
    Assert(0,b=[2,3] and p=[1]);
  od;od;od;
  Print("profiles [block pairs, uniform blocks, uniform masks, marked masks] ",st,"\n");
end;;

# The final 4f comparison.  Enumerate all independent relabellings
# of the two binary planes under the injection f, by testing rank
# preservation on the relevant lists of source and target colours.
Endpoint7:=function()
  local V,E,z,Z,c,l,lp,Y,a,b,e,k,r,s,T,st,N,other;
  V:=AsList(GF(2)^4);E:=IdentityMat(4,GF(2));
  z:=E[1];Z:=[z,E[2],z+E[2]];c:=E[3];st:=[0,0,0,0];
  for l in Difference(V,[Zero(z),z,c]) do
    lp:=l+c;
    for e in [0,1] do for k in [0,1] do
      Y:=[l];if e=1 then Add(Y,c);fi;if k=1 then Add(Y,z);fi;
      if RankMat(Y)<>2 then continue;fi;
      Y:=AsList(VectorSpace(GF(2),Y));
      if (l in Z)<>(z in Y) or (lp in Z)<>(c in Y) then continue;fi;
      st[1]:=st[1]+1;
      for r in V do
        if not r in Y and not r+z in Y then continue;fi;
        if r in [Zero(z),l] or r+z in [Zero(z),l] then continue;fi;
        st[2]:=st[2]+1;Assert(0,k=0 and e=1);
        if (Z[2] in Y)<>(Z[3] in Y) then continue;fi;
        st[3]:=st[3]+1;Assert(0,lp=z);
        if RankMat([z,c,r,l])=RankMat([z,Z[2],l]) then st[4]:=st[4]+1;fi;
      od;
    od;od;
  od;
  Assert(0,st[4]=0);
  Print("endpoint [planes, nonpoints, matched values, equal ranks] ",st,"\n");
end;;
Profiles7();Endpoint7();
for n7 in [16,32,64,128] do Blocks7(n7,10000);od;
QUIT;
