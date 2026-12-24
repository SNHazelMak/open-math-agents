SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
FlagTestL7:=function()
  local G,n,i,K,p,H,h,phi,pt,F,S,T,L,s,Y,Z,g,j,v,chain,parity,short,t;
  chain:=0; parity:=0; short:=0; t:=Runtime();
  for n in [8,16,32] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-t>120000 then break; fi;
      G:=SmallGroup(n,i);
      F:=FrattiniSubgroup(G);
      for K in Filtered(NormalSubgroups(G),A->Size(A)=2 and IsSubset(F,A)) do
        p:=NaturalHomomorphismByNormalSubgroup(G,K);
        for H in Filtered(MaximalSubgroups(G),A->IsSubset(A,K)) do
          h:=IsomorphismGroups(Image(p),H);
          if h=fail then continue; fi;
          phi:=x->Image(h,Image(p,x));
          pt:=function(x,k)
            while k>0 do x:=phi(x); k:=k-1; od;
            return x;
          end;
          s:=0; L:=G;
          repeat
            T:=Subgroup(G,List(GeneratorsOfGroup(L),phi));
            if Size(T)=Size(L) then break; fi;
            L:=T; s:=s+1;
          until false;
          Y:=Subgroup(G,Filtered(Elements(G),x->IsOne(pt(x,s))));
          if Size(Y)<>2^s or Size(Intersection(Y,L))<>1 then Error("flags"); fi;
          chain:=chain+1;
          if not ForAny(NormalSubgroups(G),A->Index(G,A)=4 and
             IsSubset(H,A) and IsCyclic(G/A)) then continue; fi;
          if not IsSubset(FrattiniSubgroup(H),DerivedSubgroup(G)) then Error("parity"); fi;
          for g in Filtered(Elements(Y),x->not x in H) do
            if Order(g)<=2 or IsOne(pt(g,s-1)) then Error("odd lift"); fi;
            j:=First([1..s-1],k->not IsOne(pt(g^2,s-1-k)) and IsOne(pt(g^2,s-k)));
            if j=fail or not pt(g,s-1-j)^2 in K then Error("root"); fi;
            parity:=parity+1;
            if s=3 and j>=2 then
              if not IsAbelian(Y) or g^2<>pt(g,2) or Order(phi(g))<>2 then Error("short"); fi;
              short:=short+1;
            fi;
          od;
        od;
      od;
    od;
  od;
  Print("flag quotients=",chain," odd lifts=",parity," shortest controls=",short,"\n");
end;;
RankRuleL7:=function(G)
  local F,U,E,T,eta,ga,r,k,img,V,O;
  E:=Elements(G); O:=One(G); V:=GF(2)^Length(O);
  r:=x->RankMat(x-O);
  F:=Subgroup(G,Filtered(E,x->r(x)<=1));
  U:=Subspace(V,[]); T:=0;
  for eta in Filtered(Elements(FrattiniSubgroup(G)),x->r(x)=1) do
    U:=U+Subspace(V,eta-O);
    k:=NullspaceMat(eta-O);
    for ga in Filtered(E,x->not x in F and r(x)=2) do
      img:=k*(ga-O);
      if RankMat(img)=1 then U:=U+Subspace(V,img); T:=T+1; fi;
    od;
  od;
  return [U,T];
end;;
ActiveTestL7:=function()
  local V,E,F,I,g,h,x,y,b,t,w,L,k,j,a,c,d,z,p,q,T,seen,nt,extra,full,all;
  V:=GF(2)^12; E:=Basis(V); I:=IdentityMat(12,GF(2));
  z:=E[1]; p:=E[2]; q:=E[3];
  g:=MutableCopyMat(I); h:=MutableCopyMat(I);
  g[4]:=E[4]+z; g[5]:=E[5]+E[7]; g[6]:=E[6]+E[4];
  h[5]:=E[5]+p; h[6]:=E[6]+q;
  if g^2=I or Comm(g,h)<>I or RankMat(g-I)<>3 then Error("active model"); fi;
  seen:=0; nt:=0; all:=0;
  for a in [E[8],E[9],E[8]+E[9]] do
    for c in [E[8],E[9],E[8]+E[9]] do
      if c=a then continue; fi;
      for d in [p,q,z,E[7],E[8],E[9]] do
        x:=MutableCopyMat(I); y:=MutableCopyMat(I);
        x[10]:=E[10]+a; x[11]:=E[11]+E[10];
        y[10]:=E[10]+c; y[11]:=E[11]+d;
        L:=Group(x,y);
        if ForAny(Elements(L),u->RankMat(u-I)=1 and z in Subspace(V,u-I)) then continue; fi;
        extra:=RankRuleL7(L);
        for t in [p,q,p+q] do
          b:=MutableCopyMat(I); b[12]:=E[12]+t;
          full:=RankRuleL7(Group(g,h,x,y,b));
          if full[1]<>Subspace(V,[z,p])+extra[1] then Error("two-stage rule"); fi;
          seen:=seen+1; nt:=nt+extra[2]; all:=all+full[2];
        od;
      od;
    od;
  od;
  Print("two-stage models=",seen," auxiliary pairs=",nt," full pairs=",all,"\n");
end;;
PeelL7:=function(G,s)
  local V,I,E,D,Y,A,r,k,M,ims,n,t,trace;
  I:=One(G); n:=Length(I); V:=GF(2)^n;
  E:=List(Elements(G),y->y-I);
  D:=I; Y:=Subspace(V,[]); trace:=[];
  for t in [1..s] do
    ims:=Filtered(List(E,u->D*u),a->RankMat(a)=1);
    if IsEmpty(ims) then break; fi;
    Y:=Y+Subspace(V,Concatenation(ims));
    M:=TransposedMat(Concatenation(List(ims,TransposedMat)));
    D:=NullspaceMat(M)*D;
    Add(trace,n-Length(D));
  od;
  return [Y,trace];
end;;
TestPeelL7:=function()
  local n,V,E,I,s,b,k,j,u,M,Z,active,t,check,G,g,h,c,all,L,D,full,tests;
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
      if not IsAbelian(G) or active[s]^2<>active[1] or Size(G)<>2^s then Error("active flags"); fi;
      check:=PeelL7(G,s);
      if check[1]<>Z or check[2]<>List([1..QuoInt(s+b-1,b)],j->Minimum(s,b*j)) then Error("height"); fi;
      for c in [E[1],E[s+1],E[s+2]] do
        g:=MutableCopyMat(I); h:=MutableCopyMat(I);
        g[n-2]:=E[n-2]+c; g[n-1]:=E[n-1]+E[n-2]; h[n-1]:=E[n-1]+E[s+1];
        L:=Group(g,h); D:=PeelL7(L,s);
        for t in [E[1],E[s],E[1]+E[s]] do
          M:=MutableCopyMat(I); M[n]:=E[n]+t;
          full:=PeelL7(Group(Concatenation(active,[g,h,M])),s);
          if full[1]<>Z+D[1]+Subspace(V,[t]) then Error("filtration"); fi;
          tests:=tests+1;
        od;
      od;
    od;
  od;
  Print("filtration models=",tests,"\n");
end;;
FlagTestL7();
ActiveTestL7();
TestPeelL7();
QUIT;
