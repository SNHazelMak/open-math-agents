SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("sym_body.g");;
Check := function(ok,msg)
  if not ok then Error(msg); fi;
end;;

CheckQ := function(B)
  local Q,P,T,i,j,k,t,c,N,M0,M1,M,gs;
  Q := QuaternionGroup(IsPcGroup,8);
  P := DirectProduct(Q,B);
  T := Image(Embedding(P,2));
  Q := Image(Embedding(P,1));
  i := First(Q,x->Order(x)=4);
  j := First(Q,x->x*i<>i*x);
  k := First(T,x->Order(x)=4 and ForAny(T,y->Order(y)=4 and x^y=x^-1));
  t := First(T,y->Order(y)=4 and k^y=k^-1);
  c := GroupHomomorphismByImages(P,P,[i,j,k,t],[j,i*j,k,t]);
  N := Centralizer(P,Q);
  M0 := Group(i,j,k);
  M1 := Group(i*t^2,j,k);
  Check(Order(c)=3 and Image(c,N)=N and ForAll(N,x->Image(c,x)=x),"action");
  gs := List([i,j,i*j],x->ClosureGroup(N,x));
  Check(List(gs,G->Image(c,G))=gs{[2,3,1]} and Length(Set(gs,IdGroup))=1,"cycle");
  Check(Image(c,M0)=M0 and Image(c,M1)<>M1,"movement");
  for M in [M0,M1] do
    Check(IsNormal(P,M) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2] and ClosureGroup(M,N)=P,"quotients");
    Check(AbelianInvariants(M)=AbelianInvariants(N) and Size(DerivedSubgroup(M))=Size(DerivedSubgroup(N)),"Conjecture 8 counterexample");
    Check(IdGroup(M)<>IdGroup(N),"not a witness");
    Print("P=",IdGroup(P)," M fixed=",Image(c,M)=M," M=",IdGroup(M)," N=",IdGroup(N)," G=",IdGroup(gs[1])," ab=",AbelianInvariants(M)," derived=",Size(DerivedSubgroup(M))," Pderived=",Size(DerivedSubgroup(P))," centers=",List([M,N],X->AbelianInvariants(Centre(X))),"\n");
  od;
end;;
CheckQ(SmallGroup(16,4));

CheckCube := function(H)
  local P,E,t,N,em,gens,c;
  P := DirectProduct(H,H,H);
  em := List([1..3],i->Embedding(P,i));
  gens := List(em,f->List(GeneratorsOfGroup(H),x->Image(f,x)));
  c := GroupHomomorphismByImages(P,P,Concatenation(gens),Concatenation(gens{[2,3,1]}));
  for E in MaximalSubgroupClassReps(H) do
    t := First(H,x->not x in E);
    N := ClosureGroup(Group(Concatenation(List(em,f->List(GeneratorsOfGroup(E),x->Image(f,x))))),Product(em,f->Image(f,t)));
    Check(Index(P,N)=4 and Image(c,N)=N and DerivedSubgroup(N)=DerivedSubgroup(P),"cube");
  od;
  Print("cube |P|=",Size(P)," H=",IdGroup(H)," eps=",Length(MaximalSubgroupClassReps(H)),"\n");
end;;
for h in [CyclicGroup(4),ElementaryAbelianGroup(4),DihedralGroup(IsPcGroup,8),QuaternionGroup(IsPcGroup,8)] do CheckCube(h); od;

CheckWreath := function(X)
  local H,U,A,a,b,c,G,P,B,es,action,z,r,W,l,N,ns,M;
  H := AlternatingGroup(4);
  U := DirectProduct(X,X,X,X);
  es := List([1..4],i->Embedding(U,i));
  W := List(es,f->List(GeneratorsOfGroup(X),x->Image(f,x)));
  A := Group(List(GeneratorsOfGroup(H),h->GroupHomomorphismByImages(U,U,Concatenation(W),Concatenation(W{List([1..4],i->i^h)}))));
  action := GroupHomomorphismByImages(H,A,GeneratorsOfGroup(H),List(GeneratorsOfGroup(H),h->GroupHomomorphismByImages(U,U,Concatenation(W),Concatenation(W{List([1..4],i->i^h)}))));
  G := SemidirectProduct(H,action,U);
  P := SylowSubgroup(G,2);
  B := Image(Embedding(G,2));
  c := Image(Embedding(G,1),(1,2,3));
  ns := [];
  for l in MaximalSubgroupClassReps(P) do
    if l^c<>l then
      N := Intersection(l,l^c);
      if N^c=N then AddSet(ns,N); fi;
    fi;
  od;
  Check(ns=[B],"unique wreath kernel");
  Print("wreath X=",IdGroup(X)," |P|=",Size(P)," |N|=",Size(B)," ab=",AbelianInvariants(P)," d(N)=",RankPGroup(B),"\n");
  if Size(X)=2 then return; fi;
  for r in [0,1] do
    a := Image(Embedding(G,1),(1,2)(3,4)); b := Image(Embedding(G,1),(1,3)(2,4));
    z := CyclicGroup(4);
    l := First(z,x->Order(x)=4);
    N := First(MaximalSubgroupClassReps(X),K->ForAny(MaximalSubgroupClassReps(K),L->IsNormal(X,L) and IsCyclic(X/L)));
    N := First(MaximalSubgroupClassReps(N),L->IsNormal(X,L) and IsCyclic(X/L));
    action := NaturalHomomorphismByNormalSubgroup(X,N);
    action := action*IsomorphismGroups(Image(action),z);
    M := Kernel(GroupHomomorphismByImages(P,z,Concatenation(List(Concatenation(W),x->Image(Embedding(G,2),x)),[a,b]),Concatenation(Concatenation(List(es,f->List(GeneratorsOfGroup(X),x->Image(action,x)))),[l^(2*r),One(z)])));
    Check(RankPGroup(M)<=RankPGroup(X)+4,"wreath rank");
    Print("twist=",r," d(M)=",RankPGroup(M),"\n");
  od;
end;;
CheckWreath(CyclicGroup(2));
CheckWreath(DirectProduct(CyclicGroup(4),CyclicGroup(2)));
CheckWreath(SmallGroup(16,4));

CheckSplit := function(U)
  local H,A,homs,f,S,c,P,V,z,M,N,base,gs,F,stats,T;
  H := SmallGroup(48,31);
  A := AutomorphismGroup(U);
  homs := AllHomomorphismClasses(H,A);
  stats := [0,0,0,0];
  for f in homs do
    S := SemidirectProduct(H,f,U);
    c := Image(Embedding(S,1),First(H,x->Order(x)=3));
    V := Image(Embedding(S,1),DerivedSubgroup(H));
    z := Image(Embedding(S,1),First(Centre(H),x->Order(x)=4));
    base := Image(Embedding(S,2));
    M := ClosureGroup(base,V);
    N := ClosureGroup(base,z);
    P := ClosureGroup(M,N);
    Check(IsNormal(S,P) and Index(S,P)=3 and M^c=M and N^c=N,"split");
    gs := Filtered(MaximalSubgroupClassReps(P),G->IsSubset(G,N));
    Check(Length(gs)=3 and ForAll(gs,G->G^c<>G and G^c in gs) and Length(Set(gs,IdGroup))=1,"cycle split");
    if IsSubset(DerivedSubgroup(N),CommutatorSubgroup(base,V)) then Check(DerivedSubgroup(P)=DerivedSubgroup(N),"7.3"); fi;
    Check(IdGroup(M)<>IdGroup(N),"split no witness");
    stats[1] := stats[1]+1;
    if not z^2 in Centralizer(P,base) then stats[2] := stats[2]+1; fi;
    for T in KernelsC4(P) do
      F := NaturalHomomorphismByNormalSubgroup(P,T);
      Check((T^c=T)=ForAll(GeneratorsOfGroup(P),x->Image(F,x^c)=Image(F,x)),"Lemma 2");
      if T^c=T then stats[3] := stats[3]+1; else stats[4] := stats[4]+1; fi;
    od;
  od;
  Print("split U=",IdGroup(U)," |P|=",16*Size(U)," [builds,z^2 nontrivial,fixed,moved]=",stats,"\n");
end;;
for u in [CyclicGroup(2),CyclicGroup(4),ElementaryAbelianGroup(4),QuaternionGroup(IsPcGroup,8),SmallGroup(16,2)] do CheckSplit(u); od;
CheckSplitTrivial := function()
  local H,Q,c,N;
  H := SmallGroup(48,31);
  Q := SylowSubgroup(H,2);
  c := First(H,x->Order(x)=3);
  N := Centre(H);
  Check(Size(Q)=16 and Size(N)=4 and ForAll(MaximalSubgroupClassReps(Q),X->not IsSubset(X,N) or X^c<>X),"split trivial");
  Print("split |P|=16, U=1, C4 central, any maximal containing it is moved\n");
end;;
CheckSplitTrivial();

AuditR4 := function()
  local H,U,homs,j,S,P,c,X,N,Ns,M,stats,keyN,keyM,filters,D,K,C;
  H := SmallGroup(192,191); U := SmallGroup(16,2);
  homs := AllHomomorphismClasses(H,AutomorphismGroup(U));
  stats := [0,0,0,0,0,0,0];
  filters := [0,0,0];
  for j in [1..Length(homs)] do
    S := Image(IsomorphismPcGroup(SemidirectProduct(H,homs[j],U)));
    P := SylowSubgroup(S,2);
    c := First(GeneratorsOfGroup(SylowSubgroup(S,3)),x->Order(x)=3);
    stats[1] := stats[1]+1;
    Ns := [];
    for X in MaximalSubgroupClassReps(P) do
      if X^c=X then continue; fi;
      N := Intersection(X,X^c);
      if N^c=N then AddSet(Ns,N); fi;
    od;
    for N in Ns do
      stats[2] := stats[2]+1;
      if IsAbelian(N) or DerivedSubgroup(N)=DerivedSubgroup(P) then stats[3] := stats[3]+1; continue; fi;
      keyN := CheapKey(N);
      for M in KernelsC4(P) do
        if ClosureGroup(M,N)<>P then continue; fi;
        stats[4] := stats[4]+1;
        if AbelianInvariants(M)<>AbelianInvariants(N) then continue; fi;
        stats[5] := stats[5]+1;
        if M^c<>M then stats[6] := stats[6]+1; fi;
        keyM := CheapKey(M);
        if keyN=keyM then stats[7] := stats[7]+1;
        else
          X := First([3..5],i->keyM[i]<>keyN[i]);
          filters[X-2] := filters[X-2]+1;
        fi;
        Print("sample matched ab: ",keyM[1]," derived=",keyM[2]," |P'|=",Size(DerivedSubgroup(P))," M moves=",M^c<>M," IDs M,N=",List([M,N],IdGroup)," |Z|,exp=",keyM{[3,4]},",",keyN{[3,4]},"\n");
        if M^c<>M then
          D := Intersection(M,N); K := ClosureGroup(M,FrattiniSubgroup(P)); C := Centralizer(P,M);
          Print("class=",NilpotencyClassOfGroup(P)," M'=N'? ",DerivedSubgroup(M)=DerivedSubgroup(N)," N fixed pointwise? ",ForAll(GeneratorsOfGroup(N),x->x^c=x)," forbidden inv? ",ForAny(Intersection(K,N),x->not x in D and Order(x)=2 and x in C),"\n");
        fi;
      od;
    od;
  od;
  Print("r4 H=192_191 U=16_2 [P,N,NB,M,ab,abMoved,cheap]=",stats," first separation [center order,exponent,class profile]=",filters,"\n");
end;;
AuditR4();
QUIT;
