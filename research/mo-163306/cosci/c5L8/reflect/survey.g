SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Screening survey for c5L8 strategies H5 (frame parity), H6/H9 (order multisets),
# H10 (normal subgroup counts), H7 (k(M) vs k(N) 2-adic, M~N not required).
Idx4 := function(P)
  local hom, A, subs, S, cyc, ele, X;
  hom := MaximalAbelianQuotient(P); A := Image(hom);
  subs := [];
  for S in MaximalSubgroups(A) do
    for X in MaximalSubgroups(S) do
      if not ForAny(subs, Y -> Y = X) then Add(subs, X); fi;
    od;
  od;
  cyc := []; ele := [];
  for S in subs do
    if IsCyclic(A/S) then Add(cyc, PreImage(hom, S)); else Add(ele, PreImage(hom, S)); fi;
  od;
  return [cyc, ele];
end;
OrdHist := X -> Collected(List(AsList(X), Order));
v2 := function(k) local e; e := 0; while k mod 2 = 0 do k := k/2; e := e+1; od; return e; end;
STATS := rec(cfg:=0, iso:=0, R1bad:=0, R2bad:=0, ff:=0, ordEq:=0, ordEqFF:=0, nsEq:=0, H7cnt:=0, H7bad:=0, H7unequalZ:=0);
Survey := function(n, rng, doH7)
  local i, P, L, M, N, D, t, a, b, mv, C, idC, idM, G, idG, c, oddC, v, w, oh, ns, z1, z2, kM, kN, iso, t0;
  t0 := Runtime();
  for i in rng do
    if Runtime() - t0 > 780000 then Print("TIMECAP at ", i, "\n"); break; fi;
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) < 3 then continue; fi;
    if not ForAny(AbelianInvariants(P), x -> x >= 4) then continue; fi;
    L := Idx4(P);
    if L[1] = [] then continue; fi;
    for M in L[1] do
      idM := IdGroup(M);
      for N in L[2] do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        STATS.cfg := STATS.cfg + 1;
        iso := IdGroup(N) = idM;
        if doH7 then
          z1 := Size(CommutatorSubgroup(Omega(Centre(N),2,1), M));
          z2 := Size(CommutatorSubgroup(Omega(Centre(M),2,1), N));
          if z1 <> z2 then
            STATS.H7unequalZ := STATS.H7unequalZ + 1;
            kM := Length(ConjugacyClasses(M)); kN := Length(ConjugacyClasses(N));
            if v2(kM) = v2(kN) then
              STATS.H7bad := STATS.H7bad + 1;
              if STATS.H7bad <= 5 then Print("H7 counterexample: P=", [n,i], " IdM=", idM, " IdN=", IdGroup(N), " k(M)=", kM, " k(N)=", kN, " |[O1Z(N),M]|=", z1, " |[O1Z(M),N]|=", z2, "\n"); fi;
            fi;
          fi;
        fi;
        if not iso then continue; fi;
        STATS.iso := STATS.iso + 1;
        D := Intersection(M,N);
        t := First(GeneratorsOfGroup(N), y -> not y^2 in D);
        if t = fail then t := First(N, y -> not y^2 in D); fi;
        a := First(GeneratorsOfGroup(M), y -> not y in D);
        if a = fail then a := First(M, y -> not y in D); fi;
        b := First(M, y -> not y in ClosureGroup(D,a));
        mv := [a,b,a*b];
        C := List(mv, m -> ClosureGroup(D, t*m));
        idC := List(C, IdGroup);
        G := List(mv, m -> ClosureGroup(N, m));
        idG := List(G, IdGroup);
        oddC := Filtered([1..3], v -> idC[v] = idM);
        c := Length(oddC);
        if c in [0,2] then STATS.R1bad := STATS.R1bad + 1;
          if STATS.R1bad <= 5 then Print("R1 counterexample: P=", [n,i], " rank ", RankPGroup(P), " IdM=", idM, " idC=", idC, " idG=", idG, "\n"); fi;
        fi;
        if c = 1 then
          v := oddC[1];
          if ForAny(Difference([1..3],[v]), w -> idG[w] = idG[v]) then STATS.R2bad := STATS.R2bad + 1;
            if STATS.R2bad <= 5 then Print("R2' counterexample: P=", [n,i], " IdM=", idM, " idC=", idC, " idG=", idG, "\n"); fi;
          fi;
        fi;
        if c = 3 then STATS.ff := STATS.ff + 1; fi;
        oh := List(G, OrdHist);
        if oh[1] = oh[2] and oh[2] = oh[3] then
          STATS.ordEq := STATS.ordEq + 1;
          if c = 3 then STATS.ordEqFF := STATS.ordEqFF + 1; fi;
          if STATS.ordEq <= 5 then Print("ORDEQ: P=", [n,i], " IdM=", idM, " idC=", idC, " idG=", idG, " hist=", oh[1], "\n"); fi;
        fi;
        ns := List(G, X -> Length(NormalSubgroups(X)));
        if ns[1] = ns[2] and ns[2] = ns[3] then
          STATS.nsEq := STATS.nsEq + 1;
          if STATS.nsEq <= 5 then Print("NSEQ: P=", [n,i], " IdM=", idM, " idG=", idG, " ns=", ns, "\n"); fi;
        fi;
      od;
    od;
  od;
  Print("DONE order ", n, " range ", rng[1], "..", rng[Length(rng)], " ", STATS, "\n");
end;
