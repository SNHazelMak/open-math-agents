# Independent screen of the O5 commutator identities (not a witness search).
SizeScreen([4000,24]);
LoadPackage("smallgrp");

# Lemma 4 style: K abelian normal, m outside N, [K,m] central, K <= N.
# Claim: [K, <N,m>] = [K,N][K,m], and the second commutator with <N,m> equals that with N.
tests := 0; fails := 0; nontriv := 0; deep := 0;
for n in [16, 32] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    for N in MaximalSubgroups(G) do
      if not IsNormal(G, N) then continue; fi;
      reps := List(Filtered(ConjugacyClasses(G), c -> not Representative(c) in N), Representative);
      for K in NormalSubgroups(G) do
        if not IsSubgroup(N, K) or not IsAbelian(K) or Size(K) = 1 then continue; fi;
        for m in reps do
          if not ForAll(GeneratorsOfGroup(K), k -> Comm(k, m) in Center(G)) then continue; fi;
          tests := tests + 1;
          Km := Subgroup(G, List(GeneratorsOfGroup(K), k -> Comm(k, m)));
          KN := CommutatorSubgroup(K, N);
          KG := CommutatorSubgroup(K, G);
          prod := ClosureGroup(KN, Km);
          if KG <> prod then fails := fails + 1; Print("FAIL4 ", [n,i], "\n"); fi;
          if Size(KG) > 1 then nontriv := nontriv + 1; fi;
          # second level: [KG, G] should equal [KN * Km, N] if m centralizes KN*Km,
          # which holds when Km <= Z(G) and m centralizes KN. Test the weaker claim
          # used in Lemma 4(c): if m centralizes KN, then [KN*Km, G] = [KN, N].
          if ForAll(GeneratorsOfGroup(KN), x -> x^m = x) then
            if CommutatorSubgroup(prod, G) <> CommutatorSubgroup(KN, N) then
              fails := fails + 1; Print("FAIL4c ", [n,i], "\n"); fi;
            if Size(CommutatorSubgroup(KN, N)) > 1 then deep := deep + 1; fi;
          fi;
        od;
      od;
    od;
  od;
  Print("L4 order ", n, " tests=", tests, " fails=", fails, " nontriv=", nontriv, " deep=", deep, "\n");
od;

# Lemma 5 style: m centralizes abelian normal I <= N, G = <N,m>.
# Claim [I, w(G)] = [I, w(N)] for w in {derived, Frattini, agemo}.
tests5 := 0; fails5 := 0; nontriv5 := 0;
Ag2 := function(H) return Subgroup(H, Set(List(Elements(H), x -> x^4))); end;
for n in [16, 32] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    for N in MaximalSubgroups(G) do
      reps := List(Filtered(ConjugacyClasses(G), c -> not Representative(c) in N), Representative);
      for I in NormalSubgroups(G) do
        if not IsSubgroup(N, I) or not IsAbelian(I) or Size(I) = 1 then continue; fi;
        for m in reps do
          if not ForAll(GeneratorsOfGroup(I), x -> x^m = x) then continue; fi;
          tests5 := tests5 + 1;
          for W in [DerivedSubgroup, FrattiniSubgroup, Ag2] do
            a := CommutatorSubgroup(I, W(G));
            b := CommutatorSubgroup(I, W(N));
            if a <> b then fails5 := fails5 + 1; Print("FAIL5 ", [n,i], "\n"); fi;
            if Size(a) > 1 then nontriv5 := nontriv5 + 1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("L5 order ", n, " tests=", tests5, " fails=", fails5, " nontriv=", nontriv5, "\n");
od;
Print("TOTAL L4 fails=", fails, " L5 fails=", fails5, "\n");
QUIT;
