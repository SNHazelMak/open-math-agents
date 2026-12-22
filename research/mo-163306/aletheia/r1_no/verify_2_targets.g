SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
profile := H -> Collected(List(AsList(H),Order));;
makekernels := function(P,T)
  local f;
  f:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  return Set(List(GQuotients(Image(f),T),q->PreImage(f,Kernel(q))));
end;;
done := [];;
target := function(P)
  local M,N,D,K,G,A,DN,DM,R,parts,fo,a,isok,min,k,Ms,
    z,S,ctx,gs,pm,pn,cond,theta,rank2,act,ew;
  ctx:=IdGroup(P); A:=DerivedSubgroup(P);
  if Exponent(P/A)<4 then return; fi;
  gs:=MaximalSubgroups(P); Ms:=makekernels(P,CyclicGroup(4));
  rank2:=0;
  for N in makekernels(P,ElementaryAbelianGroup(4)) do
    G:=Filtered(gs,H->IsSubgroup(H,N)); DN:=DerivedSubgroup(N); pn:=profile(N);
    parts:=List(G,H->Difference(AsList(H),AsList(N)));
    fo:=List(parts,g->Number(AsList(N),x->Comm(x,g[1]) in DN)/Size(DN));
    if List(G,H->Index(H,DerivedSubgroup(H)))<>2*fo then Print("FAIL P14 ",ctx,"\n"); fi;
    act:=Number(fo,k->k=Index(N,DN));
    min:=Minimum(List(Difference(AsList(P),AsList(N)),Order));
    ew:=List(G,profile);
    for M in Ms do
      D:=Intersection(M,N);
      if Index(P,D)<>16 then continue; fi;
      K:=First(gs,H->IsSubgroup(H,M));
      DM:=DerivedSubgroup(M); R:=ClosureGroup(DN,DM);
      isok:=IdGroup(M)=IdGroup(N);
      pm:=profile(M);
      a:=First(AsList(N),x->not x in K);
      if Size(D)=8 and IsElementaryAbelian(D) and Size(DN)=4 then
        rank2:=rank2+1;
        if NilpotencyClassOfGroup(N)<>3 or NilpotencyClassOfGroup(M)>2 then
          Print("FAIL elementary rank2 ",[ctx,IdGroup(M),IdGroup(N)],"\n");
        fi;
      fi;
      if isok and IdGroup(M/R)<>IdGroup(N/R) and not "quotient" in done then
        Add(done,"quotient");
        Print("QUOTIENT_LOSS ",[ctx,IdGroup(M),IdGroup(D),Size(DN),Size(R),
          IdGroup(M/R),IdGroup(N/R),GeneratorsOfGroup(M),GeneratorsOfGroup(N)],"\n");
      fi;
      if isok and ctx=[64,111] and not "min" in done then
        Add(done,"min");
        Print("DRAFT_DATA_COUNTEREXAMPLE ",[ctx,IdGroup(M),IdGroup(D),Size(DN),min,
          List(G,IdGroup),GeneratorsOfGroup(M),GeneratorsOfGroup(N),
          First(Difference(AsList(P),AsList(N)),x->Order(x)=2)],"\n");
      fi;
      if isok and ctx[1]=64 and Size(DN)=2 then
        if DM<>DN or act=0 or (act=3 and A<>DN) then Print("FAIL order64 structural ",ctx,"\n"); fi;
        if Length(Set(ew))=1 then Print("FAIL order64 profiles ",ctx,"\n"); fi;
      fi;
      if IsElementaryAbelian(D) and isok and Size(DN)<=2 then
        z:=a^2;
        theta:=List(AsList(M),x->Comm(z,x));
        if not ForAll(theta,x->x in DN) or not ForAll(AsList(D),x->IsOne(Comm(z,x))) then
          Print("FAIL elementary small-derived map ",ctx,"\n");
        fi;
        if Length(Set(ew))=1 and Length(Set(List(G,NilpotencyClassOfGroup)))=1 then
          Print("FAIL elementary small-derived obstruction ",ctx,"\n");
        fi;
      fi;
      if pm=pn and Length(Set(ew))=1 and not ctx in done then
        Add(done,ctx);
        k:=Number(AsList(D),x->Order(x)<=4);
        cond:=IsSubgroup(Centre(K),DerivedSubgroup(K)) and Exponent(DerivedSubgroup(K))<=2;
        Print("AGGREGATE_MATCH ",[ctx,IdGroup(M),IdGroup(N),List(G,IdGroup),
          min,IdGroup(D),Size(DN),Size(DM),cond],"\n");
        if cond then
          S:=Filtered(AsList(K),x->Order(x)<=4);
          if min<>2 or Size(Group(S))<>Length(S) or ClosureGroup(D,Group(S))<>K
            or Number(Difference(AsList(N),AsList(K)),x->Order(x)<=4)<>2*k then
            Print("FAIL E4 argument ",ctx,"\n");
          fi;
        fi;
      fi;
    od;
  od;
  if rank2>0 and not "rank2" in done then
    Add(done,"rank2"); Print("ELEMENTARY_RANK2_TESTS ",[ctx,rank2],"\n");
  fi;
end;;

for id in [21,25,30] do target(SmallGroup(32,id)); od;
for id in [61,62,111] do target(SmallGroup(64,id)); od;
for id in [78,696,1015,1077,1614,1615,1814,2048,2328] do target(SmallGroup(128,id)); od;
for id in [24,1001,30001,56065,56092] do target(SmallGroup(256,id)); od;
# Exercise the rank-two unipotent action on F2^3.
d := ElementaryAbelianGroup(8);;
g := GeneratorsOfGroup(d);;
h := GroupHomomorphismByImages(d,d,g,[g[1],g[1]*g[2],g[2]*g[3]]);;
target(DirectProduct(SemidirectProduct(Group(h),d),ElementaryAbelianGroup(4)));
testTopPowers := function()
  local pts,mul,reg,a,b,c,z,P,M,N,G,A,log;
  pts:=Cartesian([0..3],[0..3],[0..1],[0..3]);
  mul:=function(x,y)
    return [(x[1]+y[1]) mod 4,(x[2]+y[2]) mod 4,(x[3]+y[3]) mod 2,
      (x[4]+y[4]-x[2]*y[1]-2*x[3]*y[2]) mod 4];
  end;
  reg:=x->PermList(List(pts,y->Position(pts,mul(y,x))));
  a:=reg([1,0,0,0]); b:=reg([0,1,0,0]); c:=reg([0,0,1,0]); z:=reg([0,0,0,1]);
  P:=Group(a,b,c); M:=Group(b,c,z); N:=Group(a,b^2,z);
  G:=List([b,c,b*c],x->ClosureGroup(N,x));
  A:=DerivedSubgroup(P);
  log:=[IdGroup(P),IdGroup(P/M),IdGroup(P/N),IdGroup(M),IdGroup(N),
    Index(P,FrattiniSubgroup(P)),Exponent(A),Size(DerivedSubgroup(N)),Size(DerivedSubgroup(M)),
    List(G,H->Exponent(DerivedSubgroup(H)))];
  if Size(P)<>128 or NilpotencyClassOfGroup(P)<>2 or IdGroup(M)<>IdGroup(N)
    or log{[2,3,6,7,8,9,10]}<>[[4,1],[4,2],8,4,2,2,[4,2,4]] then
    Print("FAIL P12 exponent-four control ",log,"\n");
  else
    Print("P12 EXPONENT-FOUR CONTROL ",log,"\n");
  fi;
end;;
testTopPowers();
Print("TARGET DONE\n");
QUIT;
