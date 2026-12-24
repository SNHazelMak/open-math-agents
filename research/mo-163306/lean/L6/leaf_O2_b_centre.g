# Adversarial screen: does the R·2a quotient shape force Centre(H) <= A* = H cap D,
# or Centre(B) <= A*?  Not a witness search. Stops early on a counterexample.
SizeScreen([4000,24]);
LoadPackage("smallgrp");
start := Runtime();
markings := 0; hchecks := 0; cbad := 0; bbad := 0; both := 0;
for n in [64] do
  for k in [1..NrSmallGroups(n)] do
    if Runtime() - start > 300000 then Print("TIME GUARD at ", [n,k], "\n"); break; fi;
    P := SmallGroup(n, k);
    if IsAbelian(P) then continue; fi;
    nor := NormalSubgroups(P);
    Ms := Filtered(nor, X -> Index(P, X) = 4 and IsCyclic(P/X));
    Ns := Filtered(nor, X -> Index(P, X) = 4 and not IsCyclic(P/X));
    for M in Ms do for N in Ns do
      if Size(ClosureGroup(M, N)) <> n then continue; fi;
      markings := markings + 1;
      K := First(MaximalSubgroups(P), X -> IsSubset(X, M));
      D := Intersection(M, N);
      Gs := Filtered(MaximalSubgroups(P), X -> IsSubset(X, N));
      for H in Filtered(nor, X -> Index(P,X) = 4 and IsSubset(K, X) and not IsCyclic(P/X)
                 and Size(ClosureGroup(X, N)) = n) do
        F := Intersection(H, N);
        if IsSubset(D, F) then continue; fi;
        hchecks := hchecks + 1;
        As := Intersection(H, D);
        C := Centre(H);
        if not IsSubset(As, C) then
          cbad := cbad + 1;
          if cbad <= 3 then
            Print("C-not-in-A* ", [n,k], " |C|=", Size(C), " |C cap A*|=", Size(Intersection(C, As)), "\n");
          fi;
        fi;
        for G in Gs do
          B := Intersection(H, G);
          KB := Centre(B);
          if not IsSubset(As, KB) then
            bbad := bbad + 1;
            if bbad <= 3 then
              Print("Z(B)-not-in-A* ", [n,k], " |Z(B)|=", Size(KB),
                    " |Z(B) cap A*|=", Size(Intersection(KB, As)), "\n");
            fi;
          fi;
        od;
      od;
    od; od;
  od;
od;
Print("DONE markings=", markings, " H=", hchecks, " C-escape=", cbad, " ZB-escape=", bbad,
      " time=", Runtime()-start, "\n");
QUIT;
