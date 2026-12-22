SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RefKernels:=function(P)
  local all;
  all:=Set(Concatenation(List(MaximalSubgroups(P),MaximalSubgroups)));
  return Filtered(all,L->IsNormal(P,L) and IsCyclic(P/L));
end;;
RefTransfer:=function(G,L,x)
  local reps,ans,r,k;
  reps:=AsList(RightTransversal(G,L));
  ans:=One(G);
  while Length(reps)>0 do
    r:=reps[1]; k:=1;
    while not r*x^k/r in L do k:=k+1; od;
    ans:=ans*(r*x^k/r);
    reps:=Filtered(reps,s->not ForAny([0..k-1],j->r*x^j/s in L));
  od;
  return ans;
end;;
RefTriple:=function(G,L)
  local p,J;
  p:=NaturalHomomorphismByNormalSubgroup(L,DerivedSubgroup(L));
  J:=Subgroup(Image(p),List(GeneratorsOfGroup(G),x->Image(p,RefTransfer(G,L,x))));
  return [AbelianInvariants(L),AbelianInvariants(J),AbelianInvariants(Image(p)/J)];
end;;
RefPin:=function(G,N)
  local As,mx;
  As:=Filtered(MaximalSubgroups(G),A->IdGroup(A)=IdGroup(N));
  mx:=Set(MaximalSubgroups(N),IdGroup);
  return Filtered(RefKernels(G),L->IdGroup(L) in mx and ForAny(As,A->ClosureGroup(A,L)=G));
end;;
RefTest:=function(P)
  local mx,ms,ns,M,N,D,G,H,t,X,L,x,f,R,c,pm,bad,prod,pr,MM,NN,j,k,ref,ab,odd,types,marked,tk,ids;
  mx:=MaximalSubgroups(P); ms:=RefKernels(P);
  ns:=Set(Combinations(mx,2),z->Intersection(z[1],z[2]));
  c:=0; pm:=0; bad:=0; R:=[]; ref:=false;
  for M in ms do
    for N in ns do
      D:=Intersection(M,N);
      if Index(P,D)<>16 or IsAbelian(N) or IdGroup(M)<>IdGroup(N) then continue; fi;
      c:=c+1;
      G:=Filtered(mx,A->IsSubset(A,N));
      H:=List(G,A->Intersection(A,M));
      t:=First(GeneratorsOfGroup(N),u->not u^2 in D);
      f:=IsomorphismGroups(M,N);
      if not IsCyclic(N/D) or AbelianInvariants(N/Image(f,D))<>[2,2]
        or Set(H,L->Image(f,L))<>Set(Filtered(MaximalSubgroups(N),A->IsSubset(A,Image(f,D)))) then Error("descent"); fi;
      for X in Concatenation([P,N],G) do
        L:=Intersection(X,M);
        if ClosureGroup(L,t)<>X then Error("generator"); fi;
        for x in GeneratorsOfGroup(X) do
          if not RefTransfer(P,M,x)/RefTransfer(X,L,x) in DerivedSubgroup(M) then Error("P1"); fi;
        od;
        if not RefTransfer(X,L,t)/t^4 in DerivedSubgroup(L) then Error("P2 t"); fi;
        for x in GeneratorsOfGroup(L) do
          if not RefTransfer(X,L,x)/Product([0..3],i->x^(t^i)) in DerivedSubgroup(L) then Error("P2 norm"); fi;
        od;
        if X in G and not L in RefPin(X,N) then Error("P4"); fi;
      od;
      if RefTriple(P,M)[2]<>[] then pm:=pm+1; fi;
      if Length(Set(H,IdGroup))=1 then Error("H equal"); fi;
      if Length(Set(G,AbelianInvariants))=1 then
        if Length(Set(G,A->Collected(List(RefKernels(A),L->RefTriple(A,L)))))=1 then Error("T4 equal"); fi;
        if Length(Set(G,A->Collected(List(MaximalSubgroups(A),L->RefTriple(A,L)))))=1 then Error("T2 equal"); fi;
        ids:=List(G,IdGroup);
        for j in [1..2] do
          for k in [j+1..3] do
            if ids[j]=ids[k] and IdGroup(H[j])<>IdGroup(H[k]) then
              f:=IsomorphismGroups(G[j],G[k]);
              if not ForAny(AsList(AutomorphismGroup(G[k])),a->Image(a,Image(f,N))=N) then Error("N transport"); fi;
              Add(R,[ids,List(H,IdGroup),List(RefPin(G[k],N),IdGroup)]);
            fi;
          od;
        od;
      fi;
      if Size(P)=64 and not ref then
        Print("SG64 marked ",List([1..3],i->RefTriple(G[i],H[i])),"\n");
        prod:=DirectProduct(P,CyclicGroup(8)); pr:=Projection(prod,1);
        MM:=PreImage(pr,M); NN:=PreImage(pr,N);
        if IsomorphismGroups(MM,NN)=fail or Index(prod,Intersection(MM,NN))<>16 then Error("K2 product"); fi;
        Print("K2 |P|=",Size(prod)," M=N type ",IdGroup(MM)," quotients ",AbelianInvariants(prod/MM)," ",AbelianInvariants(prod/NN)," triple ",RefTriple(prod,MM),"\n");
        ref:=true;
      fi;
    od;
  od;
  Print("P1-P4 ",IdGroup(P)," checked ",c," nontrivial transfer to M ",pm," non-recovery ",R,"\n");
end;;
RefTest(SmallGroup(64,111));;
RefTest(SmallGroup(128,696));;
RefTest(SmallGroup(128,1044));;
RefExample:=function(G,N)
  Print("K1 collision ",Collected(List(RefPin(G,N),L->[IdGroup(L),RefTriple(G,L)])),"\n");
end;;
RefExample(SmallGroup(128,23),SmallGroup(64,113));;
Print("DONE\n");
QUIT;
