SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("fam1.g");;
Read("fam2.g");;
F4Dir := ".";;
Read("fam4.g");;
Read("../../evolve/evaluate.g");;

# F2's cyclic symmetry on a rank-two quotient needs a hypothesis on w.
r := F2Make(F2g[3], 4, 4, 4);;
Print("F2 w=b: order=", Size(r[1]), " d=", RankPGroup(r[1]),
      " |P:<t>Phi(P)|=", Index(r[1], ClosureGroup(FrattiniSubgroup(r[1]), r[2][1])), "\n");
for name in ["cand_F1.g", "cand_F2.g", "cand_F3.g"] do
  Print(name, " ");
  Read(name);
  EvMain();
od;

# Count the F3/F4 base inputs omitted by the abelian/no-C4 filters and
# locate a nonabelian F4 example where the asserted rank trend reverses.
for ord in [16,32] do
  f3 := [0,0,0];; f4 := [0,0];;
  for id in [1..NumberSmallGroups(ord)] do
    P0 := SmallGroup(ord,id);
    ns := Filtered(NormalSubgroups(P0), U -> Index(P0,U)=4 and
          IsSubset(U,FrattiniSubgroup(P0)));
    for N0 in ns do
      b := F3Build(P0,N0);;
      j := 1;
      if IsAbelian(b[1]) then j := 2;
      elif not ForAny(AbelianInvariants(b[1]), x -> x mod 4=0) then j := 3; fi;
      f3[j] := f3[j]+1;
    od;
    for c in F4Cases(P0) do
      if IsAbelian(P0) then f4[2] := f4[2]+1;
      else
        f4[1] := f4[1]+1;
        if not IsBound(reverseExample) then
          b := F4Build(P0,c[1],c[2]);
          ms := F3Kernels(b[1]);
          m := First(ms, U -> RankPGroup(U)>RankPGroup(b[2]));
          if m<>fail then
            reverseExample := true;
            Print("F4 reversed rank: P0=", [ord,id], " N0=", IdGroup(c[1]),
                  " M0=", IdGroup(c[2]), " |P|=", Size(b[1]), " d(N)=", RankPGroup(b[2]),
                  " d(M)=", RankPGroup(m), "\n");
          fi;
        fi;
      fi;
    od;
  od;
  Print("order=", ord, " F3 [eligible,abelian,no C4]=", f3,
        " F4 [nonabelian,abelian]=", f4, "\n");
od;

# Check the setup and counting identities on selected SmallGroups inputs.
for ord in [16,32,64,128,256] do
  n := 0;; abc := 0;; t := 0;; c5 := 0;;
  for id in Filtered([1,2,3,4,5,20,50,80,100,150,200], i -> i<=NumberSmallGroups(ord)) do
    P0 := SmallGroup(ord,id);
    ms := F3Kernels(P0);
    if Length(ms)=0 or RankPGroup(P0)>5 then continue; fi;
    tt := EvTriples(P0);
    for tr in tt[2] do
      N0 := tr[1];
      gs := List(tr[2],i->tt[1][i]);
      invol := G -> Number(G,x->x^2=One(G));
      if Sum(gs,invol)<>invol(P0)+2*invol(N0) then Error("count identity"); fi;
      for M0 in ms do
        n := n+1;
        d0 := Intersection(M0,N0);
        K := ClosureGroup(M0, FrattiniSubgroup(P0));
        if Index(P0,K)<>2 or ForAny(P0,x->not x in K and x^2=One(P0)) then
          Error("Lemma A");
        fi;
        if IdGroup(M0)<>IdGroup(N0) then continue; fi;
        if Index(P0,d0)=8 and not (K in gs) then Error("Case 1"); fi;
        if Index(P0,d0)=16 then
          t := t+1;
          if K in gs or AbelianInvariants(P0/d0)<>[2,2,4] then Error("Case 2"); fi;
          W := DerivedSubgroup(M0);
          if W=DerivedSubgroup(N0) then
            A := M0/W; E := Image(NaturalHomomorphismByNormalSubgroup(M0,W),d0);
            if not ForAny([1..LogInt(Exponent(A),2)],j->
                 Index(A,ClosureGroup(E,Omega(A,2,j)))=2) then Error("Lemma 4"); fi;
            if ForAll(gs,g->IdGroup(g)=IdGroup(gs[1])) then Error("sampled witness"); fi;
            c5 := c5+1;
          fi;
        fi;
      od;
    od;
  od;
  Print("small checks order=", ord, " pairs=", n, " Case2 isomorphic=", t,
        " with equal derived (Lemma 4)=", c5, "\n");
od;

# Some small F1 parameters outside the draft's survey.
cnt := 0;; fails := 0;;
for k in [2..3] do
  for m in [2..4] do
    if 4^k*2^m > 256 then continue; fi;
    for al in [1,3..2^k-1] do
      for be in [0,2..2^k-2] do
        b := F1Build(k,m,al,be);
        if b=fail or IsAbelian(b[1]) then continue; fi;
        for M in F1Kernels(b[1]) do
          N := ClosureGroup(FrattiniSubgroup(b[1]),b[2]);
          cnt := cnt+1;
          if IdGroup(M)=IdGroup(N) then fails := fails+1; fi;
        od;
      od;
    od;
  od;
od;
Print("F1 small kernels compared: ", cnt, ", matches: ", fails, "\n");
QUIT;
