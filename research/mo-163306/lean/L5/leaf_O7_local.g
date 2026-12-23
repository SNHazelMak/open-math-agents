SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Case I: all planes in ranks 3 and 4, all possible restriction spaces,
# and all values of the additional commutator modulo the restriction.
O7Points:=function(r)
  local V,vs,Z,Y,T,Y0,z,b,v,p,s,n,m,d,B,sets,spans,L,meet,rows,pairs;
  V:=GF(2)^r;vs:=AsList(V);Z:=Subspace(V,BasisVectors(Basis(V)){[1,2]});
  rows:=0;pairs:=0;
  for Y in Subspaces(V,2) do
    for z in Filtered(vs,x->not x in Z) do
      T:=Subspace(V,Concatenation(BasisVectors(Basis(Y)),[z]));
      for Y0 in Concatenation([Y],AsList(Subspaces(Y,1))) do
        if not (Y0=Y or z in Y0) then continue;fi;
        if Dimension(Intersection(T,Z))<>1 then continue;fi;
        sets:=[];
        for v in Filtered(AsList(Z),x->not IsZero(x)) do
          s:=[];
          for b in vs do
            L:=Subspace(V,Concatenation(BasisVectors(Basis(Y0)),[v,b]));
            AddSet(s,[Number([v in T,z in L],x->x),Number([v in Y0,z in Y0],x->x)]);pairs:=pairs+1;
          od;
          Add(sets,s);
        od;
        Assert(0,IsEmpty(Intersection(sets)));rows:=rows+1;
      od;
    od;
  od;
  Print("Case I rank ",r," [restriction rows, point tests] ",[rows,pairs],"\n");
end;;

# p=2, j=4. Conjugation on T=<x,u,R> fixes x and R, adds z to u.
# Allow every possible commutator in T; check the t^2 image on K.
O7Norm:=function()
  local V,R,z,a,h,b,c,img,rows;
  V:=AsList(GF(2)^3);R:=Filtered(V,x->not IsZero(x));rows:=0;
  for a in R do for z in R do
    img:=[];
    for h in V do for b in GF(2) do for c in GF(2) do
      if not b*a in [Zero(z),z] then continue;fi;
      AddSet(img,b*a+c*z);rows:=rows+1;
    od;od;od;
    Assert(0,Length(img)<=2);
  od;od;
  Print("Case IIb-1 norm rows ",rows,"\n");
end;;

# b0=2. Treat a0,z as lines in a fixed plane.  A lift x=k1^2 fixes
# r0=rho(k1). Test the two rank-one norm bounds on all compatible rows.
O7Last:=function()
  local V,P,a,z,k,r,b,s,l,i,j,t,m,n,rows,B;
  V:=AsList(GF(2)^2);P:=Filtered(V,x->not IsZero(x));
  a:=P[1];rows:=0;
  for z in P do for r in GF(2) do
    for k in GF(2) do for b in GF(2) do for s in GF(2) do
      for l in GF(2) do for i in GF(2) do
        if l*a<>k*r*a+i*z then continue;fi;
        t:=l*a+l*r*a+s*z;m:=k*r*a+b*z+l*a;
        Assert(0,t in [Zero(z),z] and m in [Zero(z),z]);
        rows:=rows+1;
      od;od;
    od;od;od;
  od;od;
  Print("small-bottom norm and interchange rows ",rows,"\n");
  B:=List(P,v->[[v[1],v[2]],[v[2],v[2]]]);
  Assert(0,SortedList(List(B,RankMat))=[1,1,2]);
  for i in B do for j in B do
    if RankMat(i)<>1 or RankMat(j)<>2 then continue;fi;
    Assert(0,IsSubset(Filtered(V,x->IsZero(i*x)),Filtered(V,x->IsZero(j*x))));
    Assert(0,Number(V,x->IsZero(i*x))>Number(V,x->IsZero(j*x)));
  od;od;
  # G=<N,k> with k centralizing N', [k,N] abelian and centralized by k.
  # Verify the derived commutator size formula when the added triple group
  # is disjoint from gamma3(N); no witness assumption.
  n:=0;rows:=0;
  for m in [32,64] do
    for i in [1..NrSmallGroups(m)] do
      P:=SmallGroup(m,i);
      if NilpotencyClassOfGroup(P)<>3 then continue;fi;
      for V in MaximalSubgroups(P) do
        B:=DerivedSubgroup(V);
        k:=First(AsList(Centralizer(P,B)),x->not x in V and
             ForAll(GeneratorsOfGroup(V),y->Comm(Comm(x,y),x)=One(P)));
        if k=fail then continue;fi;
        t:=Subgroup(P,List(AsList(V),x->Comm(k,x)));
        if Size(Intersection(CommutatorSubgroup(t,V),CommutatorSubgroup(B,V)))>1 then continue;fi;
        n:=n+1;
        for s in AsList(V) do
          l:=Size(CommutatorSubgroup(B,Group(s)))*Size(CommutatorSubgroup(t,Group(s)));
          for z in [s,s*k] do
            Assert(0,Size(CommutatorSubgroup(DerivedSubgroup(P),Group(z)))=l);
            rows:=rows+1;
          od;
        od;
      od;
    od;
  od;
  Print("derived size formula [sections,elements] ",[n,rows],"\n");
end;;

# Check the central-involution obstruction on quotient markings (no ambient
# isomorphism assumed). Independently test the two-variable operator step.
O7Quot:=function()
  local Q,w,L,J,d,x,n,k,V,W,z,D,E,a,b,j,mixed,rows;
  rows:=0;
  for k in [4,8,16,32] do
    n:=0;
    for L in AllSmallGroups(k) do for Q in MaximalSubgroups(L) do
      for w in Filtered(AsList(Intersection(Q,Centre(L))),a->Order(a)=2) do
        J:=Group(w);
        if IdGroup(L/J)<>IdGroup(Q) then continue;fi;
        for d in Filtered(AsList(Centre(Q)),a->Order(a)=2 and not a in J) do
          Assert(0,not IsCyclic(Q));
          if Size(Q)=8 then
            Assert(0,IsAbelian(Q));
            if not IsElementaryAbelian(Q) and not w in FrattiniSubgroup(Q) then
              Assert(0,ForAny(AsList(L),a->a^2*d in J));
            fi;
          fi;
          n:=n+1;
        od;
      od;
    od;od;
    Print("quotient order ",k," marked independent pairs ",n,"\n");
  od;
  V:=AsList(GF(2)^2);W:=AsList(GF(2)^3);z:=Zero(W[1]);mixed:=0;
  for D in Tuples(W,2) do for E in Tuples(W,2) do
    if RankMat(List([1,2],j->Concatenation(D[j],E[j])))<2 then continue;fi;
    rows:=rows+1;
    for a in Filtered(V,x->x*D=z) do for b in Filtered(V,x->x*E=z) do
      if a*E=b*D and a*E<>z then
        Assert(0,RankMat(Concatenation(D,E))=1);mixed:=mixed+1;
      fi;
    od;od;
  od;od;
  Print("Case IIa [jointly injective, mixed] ",[rows,mixed],"\n");
end;;

O7Norm();
O7Last();
O7Quot();
O7Points(3);
O7Points(4);
QUIT;
