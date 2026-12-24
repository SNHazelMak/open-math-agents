SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Frame parity + link between odd star edge and odd complement.
Survey2 := function(n, rng)
  local i, P, Phi, nsC4, nsV, M, N, D, t, a, b, mv, C, idC, idM, G, stats, key, cnt, oddG, oddC, v;
  stats := rec(); cnt := 0;
  for i in rng do
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) <> 3 then continue; fi;
    Phi := FrattiniSubgroup(P);
    nsC4 := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and IsCyclic(P/X));
    if nsC4 = [] then continue; fi;
    nsV := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and IsSubgroup(X,Phi));
    for M in nsC4 do
      idM := IdGroup(M);
      for N in nsV do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        if IdGroup(N) <> idM then continue; fi;
        cnt := cnt+1;
        D := Intersection(M,N);
        t := First(GeneratorsOfGroup(P), y -> y in N and not y^2 in D);
        if t = fail then t := First(N, y -> not y^2 in D); fi;
        a := First(GeneratorsOfGroup(M), y -> not y in D);
        if a = fail then a := First(M, y -> not y in D); fi;
        b := First(M, y -> not y in ClosureGroup(D,a));
        mv := [a,b,a*b];
        C := List(mv, m -> ClosureGroup(D, t*m));
        idC := List(C, IdGroup);
        G := List(mv, m -> IdGroup(ClosureGroup(N, m)));
        oddC := Filtered([1..3], v -> idC[v] = idM);
        oddG := Filtered([1..3], v -> Number(G, x -> x = G[v]) = 1);
        key := Concatenation("nCiso", String(Length(oddC)), "_Gpat", String(Collected(List(Collected(G), x->x[2]))), "_match", String(oddC = oddG));
        if not IsBound(stats.(key)) then stats.(key) := 0; fi;
        stats.(key) := stats.(key)+1;
      od;
    od;
  od;
  Print("order ", n, " configs ", cnt, "\n");
  for key in RecNames(stats) do Print(key, " : ", stats.(key), "\n"); od;
end;
Survey2(64, [1..NumberSmallGroups(64)]);
Survey2(128, [1..NumberSmallGroups(128)]);
Survey2(256, [1..2500]);
