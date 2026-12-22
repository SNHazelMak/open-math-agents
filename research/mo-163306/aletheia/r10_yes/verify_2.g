# Run in this directory, e.g. R2:=[[256,1,1200]];; Read("verify_2.g");
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
cy4 := CyclicGroup(4);; v4 := ElementaryAbelianGroup(4);;
z4 := MinimalGeneratingSet(cy4)[1];; basis := MinimalGeneratingSet(v4);;
movedChecks:=[0,0];;

# Check Proposition A on every rank-three Case 2 pair, not just marked triples.
checkA := function(P,ph,stats)
  local f,A,q,planes,K,M,D,seen,E,theta,els,x,lines,C,b;
  f:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  A:=Image(f); q:=FrattiniSubgroup(A); els:=Elements(P); seen:=[];
  planes:=MaximalSubgroups(A);
  lines:=Set(Combinations(planes,2),x->PreImage(f,Intersection(x)));
  if Length(lines)<>7 or Group(List(els,x->x^2))<>ph then Error("Frattini"); fi;
  for K in planes do
    for M in MaximalSubgroups(K) do
      if IsSubset(M,q) then continue; fi;
      D:=Intersection(M,q);
      if Index(q,D)<>2 then Error("A1 index"); fi;
      for x in seen do
        if (x[1]=K)<>(x[2]=D) then Error("A2/A3"); fi;
      od;
      Add(seen,[K,D]);
      M:=PreImage(f,M); D:=PreImage(f,D); E:=PreImage(f,K);
      if ClosureGroup(M,ph)<>E or Intersection(M,ph)<>D then Error("A1"); fi;
      theta:=NaturalHomomorphismByNormalSubgroup(ph,D);
      if Size(Image(theta))<>2
          or Filtered(els,x->IsOne(Image(theta,x^2)))<>AsSSortedList(E) then
        Error("A2/A4: squares do not recover K");
      fi;
      for C in Filtered(lines,x->not IsSubset(E,x)) do
        if Intersection(C,E)<>ph or Intersection(C,M)<>D or ClosureGroup(M,C)<>P then
          Error("A1 pair");
        fi;
        stats[2]:=stats[2]+1;
      od;
    od;
  od;
  if Length(seen)=0 then Error("no cyclic kernel"); fi;
  stats[1]:=stats[1]+1;
  # A standard commuting triple belongs to C_P(b) for each involution b of the triple.
  for b in Filtered(List(ConjugacyClasses(P),Representative),x->Order(x)=2 and not x in ph and not x in Centre(P)) do
    if ClosureGroup(ph,Centralizer(P,b))=P then Error("B: noncentral involution"); fi;
  od;
  if Index(P,ClosureGroup(ph,Centre(P)))<=2 and not IsAbelian(P) then Error("B: central pair"); fi;
end;;

checkTriple := function(P,a,b,u,wi,s,stats)
  local g,ab,X,nu,N,over,t,ph,planes,k,m,M,D,alpha,cyc,f,R,h,v;
  g:=[a,b,u]; ph:=FrattiniSubgroup(P);
  nu:=GroupHomomorphismByImages(P,v4,g,[basis[1],basis[2],One(v4)]);
  if nu=fail then return; fi;
  N:=Kernel(nu);
  over:=List([a,b,a*b],x->ClosureGroup(N,x));
  if Image(s,N)<>N or List(over,x->Image(s,x))<>over{[2,3,1]} or
      Length(Set(over,IdGroup))<>1 then Error("L1"); fi;
  ab:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  X:=AbelianInvariants(Group(Image(ab,a),Image(ab,b)));
  if Length(X)<>2 or X[1]<>X[2] then Error("L3"); fi;
  if Order(s) mod 3<>0 or
     Set(FactorsInt(2*Order(s)/3))<>[2] then Error("C(i) order"); fi;
  t:=s^(Order(s)/3);
  if Order(t)<>3 or Image(t,over[1])=over[1] then Error("C(i) cycle"); fi;
  planes:=Filtered(MaximalSubgroups(P),K->not IsSubset(K,N));
  if Length(planes)<>4 or Filtered(planes,K->Image(t,K)=K)<>[ClosureGroup(ph,Group(a,b))]
     or ForAny(planes,K->Image(s^3,K)<>K) then Error("A'"); fi;
  for alpha in [2,1,3] do
    m:=GroupHomomorphismByImages(P,cy4,g,[z4^alpha,One(cy4),z4]);
    if m=fail then continue; fi;
    M:=Kernel(m); D:=Intersection(M,N); k:=ClosureGroup(M,ph);
    if ClosureGroup(M,N)<>P or Index(P,D)<>16 or AbelianInvariants(P/D)<>[2,2,4] then Error("L2"); fi;
    if (Image(s,D)=D)<>(alpha=2) or Image(s^3,D)<>D or
        (Image(s,k)=k)<>(alpha=2) then Error("A' branch"); fi;
    stats[3][alpha][wi]:=stats[3][alpha][wi]+1;
    if IdGroup(M)=IdGroup(N) then stats[4]:=stats[4]+1; fi;
    if IsBound(MovedOnly) and alpha<>2 then
      if Index(ph,Intersection(D,Image(s,D),Image(s^2,D)))<>8 then Error("dependent D orbit"); fi;
      if IsAbelian(D) then
        if not IsAbelian(ph) then Error("abelian moved D"); fi;
        movedChecks[1]:=movedChecks[1]+1;
      fi;
      if ForAll(GeneratorsOfGroup(DerivedSubgroup(P)),x->Image(t,x)*x^-1 in DerivedSubgroup(N)) then
        if DerivedSubgroup(M)<>DerivedSubgroup(P) then Error("trivial action on P'/N'"); fi;
        movedChecks[2]:=movedChecks[2]+1;
      fi;
    fi;
  od;
  # C(ii): test even without isomorphic kernels whenever the action is faithful.
  f:=NaturalHomomorphismByNormalSubgroup(N,DerivedSubgroup(N));
  R:=Image(f); h:=Elements(R);
  v:=List([a,b],x->PermList(List(h,y->Position(h,Image(f,PreImagesRepresentative(f,y)^x)))));
  if Size(Group(v))=4 then
    cyc:=PermList(List(h,y->Position(h,Image(f,Image(t,PreImagesRepresentative(f,y))))));
    if IdGroup(Group(Concatenation(v,[cyc])))<>[12,3] then Error("C(ii)"); fi;
    stats[5]:=stats[5]+1;
  fi;
end;;

checkFamily := function(P,ph,stats)
  local A,E,H,oa,ob,ou,i,j,l,B,J,r,t,a,b,u,ws,wi,s;
  A:=AutomorphismGroup(P); if Size(A) mod 3<>0 then return; fi;
  E:=Elements(P); H:=Action(A,E,function(x,h) return Image(h,x); end);
  for oa in Orbits(H,[1..Size(P)]) do
    i:=oa[1]; a:=E[i]; if a in ph then continue; fi;
    B:=Stabilizer(H,i);
    for ob in Orbits(B,oa) do
      j:=ob[1]; b:=E[j]; if b in ClosureGroup(ph,a) then continue; fi;
      r:=RepresentativeAction(H,i,j);
      t:=RepresentativeAction(B,j,Position(E,(a*b)^-1)^(r^-1));
      if t=fail then continue; fi;
      t:=t*r; J:=Stabilizer(B,j);
      for ou in Orbits(J,[1..Size(P)]) do
        l:=ou[1]; u:=E[l]; if u in ClosureGroup(ph,Group(a,b)) then continue; fi;
        ws:=[One(P),a^2,Comm(a,b),a^4,a^2*b^2,Comm(a,u),u^-2];
        for wi in [1..7] do
          if not Position(E,u*ws[wi])^(t^-1) in ou then continue; fi;
          s:=GroupHomomorphismByImages(P,P,[a,b,u],[b,(a*b)^-1,u*ws[wi]]);
          if s=fail or not IsBijective(s) then Error("transporter"); fi;
          checkTriple(P,a,b,u,wi,s,stats);
        od;
      od;
    od;
  od;
end;;

run2 := function(n,lo,hi)
  local start,stats,i,P,ab,ph;
  start:=Runtime(); stats:=[0,0,List([1..3],x->[0,0,0,0,0,0,0]),0,0];
  for i in [lo..hi] do
    if Runtime()-start>245000 then Print("Resume at ",i,"\n"); break; fi;
    P:=SmallGroup(n,i); ab:=AbelianInvariants(P);
    if Length(ab)<>3 or Maximum(ab)<4 then continue; fi;
    if IsBound(MovedOnly) and Minimum(ab)<4 then continue; fi;
    ph:=FrattiniSubgroup(P);
    if not IsBound(FamilyOnly) then checkA(P,ph,stats); fi;
    if not IsBound(PairsOnly) then checkFamily(P,ph,stats); fi;
  od;
  Print("Result ",n," ",lo,"-",i," ",stats," time ",Runtime()-start,"\n");
end;;
if not IsBound(R2) then R2:=List([16,32,64,128],n->[n,1,NrSmallGroups(n)]); fi;
for range2 in R2 do CallFuncList(run2,range2); od;
if IsBound(MovedOnly) then Print("Moved checks: ",movedChecks,"\n"); fi;
QUIT;
