SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Model the parity subgroup P0 with two normal subgroups M, N2.
# Use R=B(P0) cap D as the central square error. W=B(N2) cap D
# can be larger. Test the size obstruction whenever no d^2 lies in W-R.
SocSq7:=X->Subgroup(X,Filtered(AsList(Centre(X)),x->x^2=One(X)));;
Square7:=function(n,cap)
  local start,id,P,st,N,M,D,W,R,I,L,C,Q,q,T,TD,TN,TM,h,g,k;
  start:=Runtime();st:=[0,0,0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue;fi;
    I:=Filtered(AsList(P),h->h^2=One(P));
    for N in Filtered(NormalSubgroups(P),N->Index(P,N)=4 and not IsCyclic(P/N)) do
      L:=Filtered(MaximalSubgroups(P),g->IsSubset(g,N));
      if not ForAll(L,g->ForAny(I,h->h in g and not h in N)) then continue;fi;
      for M in Difference(MaximalSubgroups(P),L) do
        D:=Intersection(M,N); R:=Intersection(D,SocSq7(P));
        W:=Intersection(D,SocSq7(N));
        Q:=Filtered(I,q->q in N and not q in D and
           ForAll(GeneratorsOfGroup(P),g->Comm(q,g) in R));
        if Length(Q)=0 then continue;fi;
        q:=Q[1];st[1]:=st[1]+1;
        if not q in Centre(P) then st[2]:=st[2]+1;fi;
        TD:=Subgroup(D,Filtered(AsList(D),h->h^2 in R));
        TM:=Subgroup(M,Filtered(AsList(M),h->h^2 in SocSq7(M)));
        TN:=Subgroup(N,Filtered(AsList(N),h->h^2 in W));
        Assert(0,Index(TM,Intersection(TM,D))=4);
        if W<>R then st[3]:=st[3]+1;fi;
        if ForAny(AsList(D),h->h^2 in W and not h^2 in R) then
          st[4]:=st[4]+1;continue;
        fi;
        st[5]:=st[5]+1;
        Assert(0,TN=ClosureGroup(TD,q) and Size(TM)>=2*Size(TN));
        if Size(TM)=2*Size(TN) then st[6]:=st[6]+1;fi;
      od;
    od;
  od;
  Print("square ",n," [controls, moving q, W>R, square exists, squeeze, sharp] ",st,"\n");
end;;

# Point lift normalization modulo the visible value in a four-space.
NormSq7:=function()
  local V,st,x,y,z,a,b,L,g,j,c,B,r,vis;
  V:=AsList(GF(2)^4);st:=[0,0,0,0];
  x:=V[2];y:=First(V,t->not t in [Zero(x),x]);L:=[x,y,x+y];
  for z in Difference(V,Concatenation([Zero(x)],L)) do
    for a in V do for b in V do
      B:=[a,b,a+b];
      vis:=Filtered([1..3],j->B[j] in [Zero(x),z,L[j],L[j]+z]);
      st[1]:=st[1]+1;
      if RankMat([a,b,z])<=2 then
        st[2]:=st[2]+1;Assert(0,Length(vis)>0);
      fi;
      if Length(vis)=3 then
        st[3]:=st[3]+1;
        if not ForAll(B,t->t in [Zero(x),z]) then
          st[4]:=st[4]+1;
          Assert(0,ForAll([1..3],j->B[j]+L[j] in [Zero(x),z]));
        fi;
      fi;
    od;od;
  od;
  Print("normalization [pairs, low rank, all visible, w adjustment] ",st,"\n");
end;;
for n7 in [16,32,64,128] do Square7(n7,18000);od;
NormSq7();
QUIT;
