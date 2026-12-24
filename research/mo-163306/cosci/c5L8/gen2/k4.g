SizeScreen([4000,24]);
LoadPackage("smallgrp");
# K4-frame survey: for Case-2 configurations (P,M,N), MN=P, M~N (any G's),
# compute the four complements C_0=N, C_v=D<t m_v> and the six edges.
Survey := function(n)
  local nr, i, P, Phi, nsC4, nsV, M, N, D, t, a, b, mv, C, E, idN, idM, idC, idG, idE, stats, key, v, w, edgesAt, harm, idK, K, x, cnt, pat;
  stats := rec(); cnt := 0;
  nr := NumberSmallGroups(n);
  for i in [1..nr] do
    P := SmallGroup(n,i);
    if IsAbelian(P) or Rank(P) < 3 then continue; fi;
    Phi := FrattiniSubgroup(P);
    nsV := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and IsSubgroup(X,Phi));
    nsC4 := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and IsCyclic(P/X));
    for M in nsC4 do
      idM := IdGroup(M);
      for N in nsV do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        if IdGroup(N) <> idM then continue; fi;
        cnt := cnt+1;
        D := Intersection(M,N);
        t := First(N, y -> not y^2 in D);
        a := First(M, y -> not y in D);
        b := First(M, y -> not y in ClosureGroup(D,a));
        mv := [a,b,a*b];
        C := [N];
        for v in [1..3] do Add(C, ClosureGroup(D, t*mv[v])); od;
        idC := List(C, IdGroup);
        # edges indexed by unordered pairs of {1..4} (1 = N)
        E := rec();
        for v in [1..4] do for w in [v+1..4] do
          E.(Concatenation(String(v),String(w))) := IdGroup(ClosureGroup(C[v],C[w]));
        od; od;
        harm := [];
        for v in [1..4] do
          edgesAt := List(Filtered([1..4], w->w<>v), w -> E.(Concatenation(String(Minimum(v,w)),String(Maximum(v,w))))); 
          Add(harm, Size(Set(edgesAt)));
        od;
        pat := [Number([2..4], v -> idC[v]=idM), harm];
        key := String(pat);
        if not IsBound(stats.(key)) then stats.(key) := 0; fi;
        stats.(key) := stats.(key)+1;
      od;
    od;
  od;
  Print("order ", n, " configs ", cnt, "\n");
  for key in RecNames(stats) do Print(key, " : ", stats.(key), "\n"); od;
end;
Survey(32);
Survey(64);
