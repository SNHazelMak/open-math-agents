# L5 leaf_O2: screen of the elementary structure used in L5/leaf_O2_draft.md sec 2-4.
# Case-2 markings (P,M,N): M,N normal, P/M ~ C4, P/N ~ C2^2, MN = P, |M| = |N| (no M~N assumed).
# For every normal H <= K with HN = P, P/H ~ C2^2 and F = H cap N not <= D, check
#  (T1) HD = K;  (T2) [D : H cap D] = 2;  (T3) P/(H cap D) abelian of type C4 x C2^3;
#  (T4a) [G_i cap K : H cap G_i] = 2; (T4 info) count min-order g in G_i\(K u B) with g^2 not in F\D.
#  (T5) every g in P \ K has g^2 in t^2 (H cap D) or t^2 d (H cap D)  i.e. in (N cap K) \ D.
SizeScreen([4000,24]);
LoadPackage("smallgrp");
start := Runtime();
markings := 0; bad := 0; hchecks := 0; t4 := 0; t4other := 0;
for n in [32, 64] do
  for k in [1..NrSmallGroups(n)] do
    if Runtime() - start > 480000 then Print("TIME GUARD at ", [n,k], "\n"); break; fi;
    P := SmallGroup(n, k);
    if IsAbelian(P) then continue; fi;
    nor := NormalSubgroups(P);
    Ms := Filtered(nor, X -> Index(P, X) = 4 and IsCyclic(P/X));
    Ns := Filtered(nor, X -> Index(P, X) = 4 and not IsCyclic(P/X));
    for M in Ms do for N in Ns do
      if Size(ClosureGroup(M, N)) <> n then continue; fi;
      markings := markings + 1;
      K := First(MaximalSubgroups(P), X -> IsSubset(X, M));
      D := Intersection(M, N); NKx := Intersection(N, K);
      Gs := Filtered(MaximalSubgroups(P), X -> IsSubset(X, N));
      for H in Filtered(nor, X -> Index(P,X) = 4 and IsSubset(K, X) and not IsCyclic(P/X)
                 and Size(ClosureGroup(X, N)) = n) do
        F := Intersection(H, N);
        if IsSubset(D, F) then continue; fi;
        hchecks := hchecks + 1;
        As := Intersection(H, D);
        if ClosureGroup(H, D) <> K then bad := bad + 1; Print("BAD T1 ", [n,k], "\n"); fi;
        if Index(D, As) <> 2 then bad := bad + 1; Print("BAD T2 ", [n,k], "\n"); fi;
        if AbelianInvariants(P/As) <> [2,2,2,4] or not IsAbelian(P/As) then
          bad := bad + 1; Print("BAD T3 ", [n,k], " ", AbelianInvariants(P/As), "\n"); fi;
        for g in Filtered(Elements(P), g -> not g in K) do
          if not (g^2 in NKx and not g^2 in D) then bad := bad + 1; Print("BAD T5 ", [n,k], "\n"); fi;
        od;
        for G in Gs do
          B := Intersection(H, G);
          if Index(Intersection(G, K), B) <> 2 then bad := bad + 1; Print("BAD T4a ", [n,k], "\n"); fi;
          ext := Filtered(Elements(G), g -> not g in B);
          mo := Minimum(List(ext, Order));
          for g in Filtered(ext, g -> Order(g) = mo and not g in K) do
            t4 := t4 + 1;
            if not (g^2 in F and not g^2 in D) then t4other := t4other + 1; fi;
          od;
        od;
      od;
    od; od;
  od;
  Print("order ", n, " cumulative (markings,H-checks,T4-elements,T4-sq-not-in-F-minus-D(info),bad) = ", [markings, hchecks, t4, t4other, bad], "\n");
od;
Print("DONE bad=", bad, "\n");
QUIT;


