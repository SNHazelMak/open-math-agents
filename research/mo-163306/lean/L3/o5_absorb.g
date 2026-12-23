# O5 Lemma 5 (absorption) sanity test.
# G finite 2-group, N maximal, K <= N abelian normal in G, m in G\N with
# m^2 in C_G(K) and [N,m] <= C_G(K).  Claim: [K,w(G)] = [K,w(N)] for
# w in {Phi, gamma_2, gamma_3, Agemo_2}.  Also: for J <= K normal in G with
# m centralizing J: [J,X(G)] = [J,X(N)] for X in {id, Phi, gamma_2}.
SizeScreen([4000,24]);
LoadPackage("smallgrp");
Ag2 := G -> Subgroup(G, List(GeneratorsOfGroup(G), x -> x^4));
Ag2 := function(G) return Subgroup(G, Set(List(Elements(G), x -> x^4))); end;
tests := 0; fails := 0; nontriv := 0; start := Runtime();
for n in [16, 32, 64] do
  for i in [1..NrSmallGroups(n)] do
    if Runtime() - start > 420000 then break; fi;
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    nor := NormalSubgroups(G);
    for N in MaximalSubgroups(G) do
      Ks := Filtered(nor, K -> IsSubgroup(N, K) and IsAbelian(K) and Size(K) > 1);
      reps := List(Filtered(ConjugacyClasses(G), c -> not Representative(c) in N), Representative);
      for K in Ks do
        CK := Centralizer(G, K);
        if not IsSubgroup(CK, CommutatorSubgroup(N, CK)) then fi;
        for m in reps do
          if not m^2 in CK then continue; fi;
          if not ForAll(GeneratorsOfGroup(N), x -> Comm(x, m) in CK) then continue; fi;
          # need [n,m] in CK for all n in N: CK normal, so generators suffice
          tests := tests + 1;
          H := ClosureGroup(N, m);  # = G
          for W in [FrattiniSubgroup, DerivedSubgroup, g -> CommutatorSubgroup(DerivedSubgroup(g), g), Ag2] do
            a := CommutatorSubgroup(K, W(H)); b := CommutatorSubgroup(K, W(N));
            if a <> b then fails := fails + 1; Print("FAIL ", [n,i], "\n"); fi;
            if Size(a) > 1 then nontriv := nontriv + 1; fi;
          od;
          # J-level: J = [K,N] normal; if m centralizes J then [J,G]=[J,N]
          J := CommutatorSubgroup(K, N);
          if ForAll(GeneratorsOfGroup(J), j -> j^m = j) then
            if CommutatorSubgroup(J, H) <> CommutatorSubgroup(J, N) then
              fails := fails + 1; Print("FAILJ ", [n,i], "\n"); fi;
          fi;
        od;
      od;
    od;
  od;
  Print("order ", n, " done: tests=", tests, " fails=", fails, " nontrivial=", nontriv, "\n");
od;
Print("TOTAL tests=", tests, " fails=", fails, " nontrivial=", nontriv, "\n");
QUIT;
