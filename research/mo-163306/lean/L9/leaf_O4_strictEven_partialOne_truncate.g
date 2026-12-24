SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Matrix family of L7b TestPeelL7. Start *after* taking Frattini fixed points.
L9Truncate:=function(G,s)
  local I,V,E,D,Y,M,A,t,ims;
  I:=One(G); V:=GF(2)^Length(I);
  E:=List(Elements(G),y->y-I);
  A:=List(Elements(FrattiniSubgroup(G)),y->y-I);
  D:=NullspaceMat(TransposedMat(Concatenation(List(A,TransposedMat))));
  Y:=Subspace(V,[]);
  for t in [1..s] do
    ims:=Filtered(List(E,u->D*u),a->RankMat(a)=1);
    if IsEmpty(ims) then break; fi;
    Y:=Y+Subspace(V,Concatenation(ims));
    M:=TransposedMat(Concatenation(List(ims,TransposedMat)));
    D:=NullspaceMat(M)*D;
  od;
  return Y;
end;;

L9Flags:=function()
  local n,V,E,I,s,b,j,u,M,Z,active,t,G,g,h,c,L,D,full,tests;
  tests:=0;
  for s in [4..6] do
    n:=3*s+4; V:=GF(2)^n; E:=Basis(V); I:=IdentityMat(n,GF(2));
    for b in [1,2] do
      active:=[]; Z:=Subspace(V,E{[1..s-1]});
      for j in [1..s] do
        M:=MutableCopyMat(I); u:=2*s+s-j+1;
        M[u]:=E[u]+E[1+((j-1) mod (s-1))];
        if j>b then M[u+b]:=E[u+b]+E[s+j]; fi;
        if j=s then M[3*s]:=E[3*s]+E[2*s+1]; fi;
        Add(active,M);
      od;
      G:=Group(active);
      if Size(G)<>2^s or active[s]^2<>active[1] or L9Truncate(G,s)<>Z then
        Error("truncated active cycle");
      fi;
      for c in [E[1],E[s+1],E[s+2]] do
        g:=MutableCopyMat(I); h:=MutableCopyMat(I);
        g[n-2]:=E[n-2]+c; g[n-1]:=E[n-1]+E[n-2]; h[n-1]:=E[n-1]+E[s+1];
        L:=Group(g,h); D:=L9Truncate(L,s);
        for t in [E[1],E[s],E[1]+E[s]] do
          M:=MutableCopyMat(I); M[n]:=E[n]+t;
          full:=L9Truncate(Group(Concatenation(active,[g,h,M])),s);
          if full<>Z+D+Subspace(V,[t]) then Error("truncated line sum"); fi;
          tests:=tests+1;
        od;
      od;
    od;
  od;
  Print("truncated matrix groups=",tests,"\n");
end;;

L9Cutoff:=function()
  local n,i,G,K,p,H,h,phi,E,A,T,F,s,b,j,r,k,cnt,started;
  cnt:=[0,0]; started:=Runtime();
  for n in [8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>50000 then break; fi;
      G:=SmallGroup(n,i); F:=FrattiniSubgroup(G);
      for K in Filtered(NormalSubgroups(G),x->Size(x)=2 and IsSubset(F,x)) do
        p:=NaturalHomomorphismByNormalSubgroup(G,K);
        for H in MaximalSubgroups(G) do
          h:=IsomorphismGroups(Image(p),H); if h=fail then continue; fi;
          phi:=x->Image(h,Image(p,x)); A:=[TrivialSubgroup(G)];
          repeat
            T:=Subgroup(G,Filtered(Elements(G),x->phi(x) in Last(A)));
            if T=Last(A) then break; fi;
            Add(A,T);
          until false;
          s:=Length(A)-1; b:=LogInt(Size(Intersection(Last(A),F)),2);
          if Intersection(Last(A),F)<>A[b+1] then Error("Frattini kernel"); fi;
          cnt[1]:=cnt[1]+1;
          if not ForAny(NormalSubgroups(G),x->Index(G,x)=4 and IsSubset(H,x) and IsCyclic(G/x)) then continue; fi;
          j:=First([1..s],k->not IsElementaryAbelian(A[k+1]));
          if j=fail or s-b<j-1 then Error("missing active period"); fi;
          cnt[2]:=cnt[2]+1;
        od;
      od;
    od;
  od;
  Print("quotient cutoffs [all,parity]=",cnt,"\n");
end;;
L9Flags();;
L9Cutoff();;
QUIT;
