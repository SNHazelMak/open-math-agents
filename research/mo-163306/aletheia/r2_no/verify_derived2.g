SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
bad := 0;;
check := function(test,label,tag)
  if not test then bad := bad+1; Print("FAIL ",label," ",tag,"\n"); fi;
end;;
stats := [];;
scan := function(P,tag)
  local ab,A,Ms,Ns,M,N,D,F,H,R,Gs,B,t,u,v,Q,k,j,r,S,a,c,tags,alpha;
  ab := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  A := Image(ab);
  if Exponent(A)<4 then return; fi;
  Ms := Filtered(Set(List(GQuotients(A,CyclicGroup(4)),q->PreImage(ab,Kernel(q)))),
                 M->Size(DerivedSubgroup(M))=2);
  if IsEmpty(Ms) then return; fi;
  Ns := Filtered(Set(List(GQuotients(A,ElementaryAbelianGroup(4)),q->PreImage(ab,Kernel(q)))),
                 N->Size(DerivedSubgroup(N))=2);
  for N in Ns do
    F := DerivedSubgroup(N);
    Gs := Filtered(MaximalSubgroups(P),G->IsSubgroup(G,N));
    B := List(Gs,DerivedSubgroup);
    for M in Ms do
      D := Intersection(M,N);
      if Index(P,D)<>16 then continue; fi;
      H := DerivedSubgroup(M);
      stats[1] := stats[1]+1;
      if H=F then continue; fi;
      stats[2] := stats[2]+1;
      R := ClosureGroup(F,H);
      t := First(AsList(N),x->not x^2 in D);
      u := List(Gs{[1,2]},G->First(AsList(Intersection(G,M)),x->not x in D));
      Add(u,u[1]*u[2]);
      Q := List(u,x->Comm(t,x));
      check(IsAbelian(D) and IsSubgroup(Centre(P),R),"distinct setup",tag);
      a := List(Q,q->Comm(q,t));
      c := List([1..3],k->Comm(Q[k],u[k]));
      check(a[3]=a[1]*a[2] and c[3]=c[1]*c[2] and ForAll(a,x->x in F)
            and ForAll(c,x->x in H),"two additive maps",tag);
      check(Comm(Q[1],u[2])=Comm(Q[2],u[1]),"cross identity",tag);
      for j in [1..3] do
        S := CommutatorSubgroup(B[j],Gs[j]);
        check(S=Group(a[j],c[j]),"third terms",tag);
      od;
      if ForAny(Concatenation(a,c),x->not IsOne(x)) then stats[3]:=stats[3]+1; fi;
      if Length(Set(List([1..3],j->Size(Group(a[j],c[j])))))=1 then
        stats[4] := stats[4]+1;
        check(ForAll(Concatenation(a,c),IsOne),"equal third terms force class two",tag);
        check(Q[3]^2=Q[1]^2*Q[2]^2 and ForAll(Q,q->q^2 in F),"squared map",tag);
        if ForAny(Q,q->not IsOne(q^2)) then stats[5]:=stats[5]+1; fi;
        if Length(Set(List(B,Exponent)))=1 then
          stats[6]:=stats[6]+1;
          check(ForAll(Q,q->IsOne(q^2)) and t^2 in Centre(P),"central square",tag);
        fi;
      fi;
    od;
  od;
end;;
catalogue := function(order,ids)
  local j;
  stats := [0,0,0,0,0,0];
  for j in ids do scan(SmallGroup(order,j),[order,j]); od;
  Print("catalogue ",order," groups ",Length(ids)," counts ",stats,"\n");
end;;
if not IsBound(ControlsOnly) then
  catalogue(32,[1..NrSmallGroups(32)]);
  catalogue(64,[1..NrSmallGroups(64)]);
  catalogue(128,[302,462,486,696,1018,1023,1044,1077,1614,1615,1647,2328]);
  catalogue(256,[1,112,900,3060,6739,13340,16000,30000,56092]);
fi;

# Commutator-pencil controls for the common-derived argument.
rankData := function(G)
  local J, row, sub, out;
  J := DerivedSubgroup(G);
  out := [];
  for row in Filtered(AsList(J),r->not IsOne(r)) do
    sub := Group(row);
    Add(out,[sub,LogInt(Size(G)/Number(G,
      x->ForAll(GeneratorsOfGroup(G),y->Comm(x,y) in sub)),2)]);
  od;
  return out;
end;;
controls := function()
local B8,Cases,Base,L,L1,L2,F1,F2,ranklist,J0,proj,E,refl,U,G,W,F,rad,
      H,J,cyclicCases,sharedCases,kleins,k1,k2,K;
B8 := DihedralGroup(8);
Cases := [SmallGroup(32,6),SmallGroup(32,8),SmallGroup(32,22),SmallGroup(32,27),
          SmallGroup(32,30),SmallGroup(32,49)];
stats := [0,0,0,0,0,0];
for Base in Cases do scan(DirectProduct(Base,B8),[256,IdGroup(Base),"x D8"]); od;
Print("constructed order 256 counts ",stats,"\n");
L := DirectProduct(B8,B8);
L1 := Image(Embedding(L,1),B8);;
L2 := Image(Embedding(L,2),B8);;
F1 := DerivedSubgroup(L1);;
F2 := DerivedSubgroup(L2);;
ranklist := rankData(L);
Print("split-radical ranks ",SortedList(List(ranklist,e->e[2])),"\n");
check(SortedList(List(ranklist,e->e[2]))=[2,2,4],"split ranks",IdGroup(L));
rad := function(G,J)
  return Group(Filtered(AsList(G),x->ForAll(GeneratorsOfGroup(G),y->Comm(x,y) in J)));
end;
check(rad(L,F1)=ClosureGroup(L1,Centre(L)) and rad(L,F2)=ClosureGroup(L2,Centre(L)),
      "radicals reconstruct the unordered factors",IdGroup(L));

J0 := Group(GeneratorsOfGroup(F1)[1]*GeneratorsOfGroup(F2)[1]);;
proj := NaturalHomomorphismByNormalSubgroup(L,J0);;
E := Image(proj);;
refl := First(AsList(L2),x->Order(x)=2 and not x in Centre(L2));;
U := ClosureGroup(Image(proj,L1),Image(proj,refl));;
G := DirectProduct(E,B8);;
U := Image(Embedding(G,1),U);;
W := Image(Embedding(G,1),E);;
F := DerivedSubgroup(W);;
ranklist := rankData(G);;
Print("unique-radical ranks ",SortedList(List(ranklist,e->e[2])),"\n");
check(SortedList(List(ranklist,e->e[2]))=[2,4,6] and First(ranklist,e->e[2]=2)[1]=F,
      "canonical line when the restriction has rank four",IdGroup(G));
check(Index(U,Centre(U))=4 and not IsSubgroup(Centre(G),Centre(U))
      and DerivedSubgroup(U)=F and First(ranklist,e->e[2]=2)[1]=F,
      "canonical line when intersection centre is noncentral",IdGroup(G));

cyclicCases:=0; sharedCases:=0;
for K in [8,16,32] do
  for G in AllSmallGroups(K) do
    H := Filtered(MaximalSubgroups(G),IsCyclic);
    for F in H do
      if not IsCyclic(G) then
        J := Group(List(AsList(F),x->x^2));
        check(Group(List(AsList(G),x->x^2))=J,"cyclic index-two square subgroup",IdGroup(G));
        cyclicCases := cyclicCases+1;
      fi;
    od;
    if Length(H)>1 then
      check(Intersection(H[1],H[2])=Group(List(AsList(G),x->x^2)),
            "two cyclic index-two subgroups",IdGroup(G));
      sharedCases:=sharedCases+1;
    fi;
  od;
od;
kleins := Filtered(MaximalSubgroups(B8),H->not IsCyclic(H));
k1 := kleins[1]; k2:=kleins[2];
check(CommutatorSubgroup(k1,B8)=Centre(B8) and CommutatorSubgroup(k2,B8)=Centre(B8)
      and Intersection(k1,k2)=Centre(B8),"dihedral Klein four case",IdGroup(B8));
Print("cyclic index-two checks ",[cyclicCases,sharedCases],"\n");
end;;
controls();
Print("failures ",bad,"\n");
QUIT;
