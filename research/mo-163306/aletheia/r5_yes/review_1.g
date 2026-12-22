LoadPackage("smallgrp");;
SizeScreen([4000,24]);;

CheckCosets := function(P, stats)
  local D, pi, Q, t, k, n, c, e, T, elt, z, C, V, cyclics, kleins, counts,
        f, a, j, allsame, y, x, powers, val;
  e := One(P);
  for D in NormalSubgroups(P) do
    if Index(P,D)<>16 or not IsAbelian(D) then continue; fi;
    pi := NaturalHomomorphismByNormalSubgroup(P,D);
    Q := Image(pi);
    if not IsAbelian(Q) or AbelianInvariants(Q)<>[2,2,4] then continue; fi;
    stats[1] := stats[1]+1;
    elt := Elements(Q);
    counts := [];
    for z in elt do
      t := PreImagesRepresentative(pi,z);
      powers := [];
      for k in [1..Maximum(3,LogInt(Exponent(P),2))] do
        n := 2^k;
        c := Number(D,d->(d*t)^n=e);
        if k<=3 then stats[2] := stats[2]+1; fi;
        T := d->Product([0..n-1],i->d^(t^(-i)));
        if not ForAll(D,d->T(d)*t^n=(d*t)^n)
            or (c<>0 and (c<>Number(D,d->T(d)=e) or c<>2^LogInt(c,2))) then
          Error("norm or count failure");
        fi;
        Add(powers,c);
      od;
      Add(counts,powers);
    od;
    f := z->counts[Position(elt,z)];
    cyclics := Filtered(AllSubgroups(Q),A->Size(A)=4 and IsCyclic(A));
    kleins := Filtered(AllSubgroups(Q),A->Size(A)=4 and not IsCyclic(A));
    for C in cyclics do
      a := First(C,g->Order(g)=4);
      if f(a)<>f(a^-1) then Error("inversion"); fi;
      j := PositionProperty(f(a^2),i->i>0);
      y := f(a^2)[j];
      if f(a)[j]<>0 then Error("squaring"); fi;
      for V in kleins do
        if Size(Intersection(C,V))>1 then continue; fi;
        stats[3] := stats[3]+1;
        val := List(Filtered(V,g->g<>One(Q)),f);
        allsame := Length(Set(val))=1;
        if allsame then
          stats[4] := stats[4]+1;
          x := val[1][j];
          if 3*x=y or Sum(val)=f(a^2)+2*f(a) then Error("fixed kernel"); fi;
          if x=0 then stats[5] := stats[5]+1; fi;
        fi;
      od;
    od;
  od;
end;;

ScanOrders := function()
  local s, ids, i, stats;
  for s in [16,32,64,128,256] do
    if s<=64 then ids := [1..NrSmallGroups(s)];
    elif s=128 then ids := [696,914,988,1082,1614,1615];
    else ids := [6647,6723,6757,7668,7676,7687,7688,10515,13325]; fi;
    stats := [0,0,0,0,0];
    for i in ids do CheckCosets(SmallGroup(s,i),stats); od;
    Print(s," groups=",Length(ids)," [D,counts(k<=3),markings,equal profiles,equal with x=0]=",stats,"\n");
  od;
end;;

SplitExamples := function()
  local H, Z, V, h, U, S, F, A, P, N, M, d, u, x, y, count, i, cosets, c;
  H := DirectProduct(CyclicGroup(4),AlternatingGroup(4));
  Z := Image(Embedding(H,1));
  V := SylowSubgroup(Image(Embedding(H,2)),2);
  h := First(H,g->Order(g)=3);
  for u in [1,2,4,8,16] do
    count := 0;
    for i in [1..NrSmallGroups(u)] do
      U := SmallGroup(u,i);
      if not IsAbelian(U) then continue; fi;
      for F in AllHomomorphismClasses(H,AutomorphismGroup(U)) do
        S := SemidirectProduct(H,F,U);
        d := Image(Embedding(S,2));
        A := Embedding(S,1);
        M := ClosureGroup(d,Image(A,V));
        N := ClosureGroup(d,Image(A,Z));
        P := ClosureGroup(M,N);
        c := Image(A,h);
        cosets := Filtered(AsList(V),g->g<>One(V));
        x := List(cosets,v->Number(d,g->Order(g*Image(A,v))=2));
        y := Number(Difference(AsList(N),AsList(d)),g->Order(g)=2);
        if Size(P)<>16*u or Intersection(M,N)<>d or N^c<>N or M^c<>M
           or Length(Set(x))<>1 or x[1]=0 or Sum(x)=y or IdGroup(M)=IdGroup(N) then
          Error("split example");
        fi;
        count := count+1;
      od;
    od;
    Print("split |P|=",16*u," actions=",count,"\n");
  od;
end;;

Exceptions := function()
  local P, z, u, v, tau, M, N, D, w, t, B, s, f, cnt;
  P := AbelianGroup([8,2,2]);
  z := IndependentGeneratorsOfAbelianGroup(P);
  u := Filtered(z,x->Order(x)=2);
  v := u[2]; u := u[1]; z := First(z,x->Order(x)=8);
  tau := GroupHomomorphismByImages(P,P,[z,u,v],[z,v,u*v]);
  N := Group(z); M := Group(u,z^2*v); D := Intersection(M,N);
  if Order(tau)<>3 or Image(tau,N)<>N or Image(tau,M)=M or Image(tau,D)<>D
     or not IsCyclic(P/M) or AbelianInvariants(P/N)<>[2,2] then Error("moved D"); fi;
  Print("moved M and stable D: ",IdGroup(P)," D=",Size(D)," intersection=",
        Size(Intersection(M,Image(tau,M)))," involutions=",
        List([u,z^2*v,z^2*u*v],w->Number(D,d->Order(d*w)=2)),"\n");
  B := DihedralGroup(IsPcGroup,8); s := CyclicGroup(2);
  t := First(B,b->Order(b)=2 and not b in Centre(B));
  f := GroupHomomorphismByImages(s,AutomorphismGroup(B),GeneratorsOfGroup(s),[InnerAutomorphism(B,t)]);
  P := SemidirectProduct(s,f,B);
  cnt := Number(Difference(AsList(P),AsList(Image(Embedding(P,2)))),g->Order(g)=2);
  Print("nonabelian D example: ",IdGroup(P)," outside involutions=",cnt,"\n");
end;;

Exceptions();
ScanOrders();
SplitExamples();
Print("PASS\n");
QUIT;
