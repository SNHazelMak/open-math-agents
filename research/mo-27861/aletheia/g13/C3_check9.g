for n in [729, 2187] do
  nr := NrSmallGroups(n);
  fam := 0;
  pg := 0;
  for i in [1..nr] do
    G := SmallGroup(n, i);
    if Length(AbelianInvariants(G)) = 2
       and NilpotencyClassOfGroup(G) >= 3
       and Size(Centre(G)) >= 9 then
      fam := fam + 1;
      A := AutomorphismGroup(G);
      if IsPGroup(A) and PrimePGroup(A) = 3 then
        pg := pg + 1;
        Print("ORDER ", n, " PG3 ", i, " AUT ", Size(A), "\n");
      fi;
    fi;
  od;
  Print("COUNT ", n, " family ", fam, " pg3 ", pg, "\n");
od;
Print("DONE\n");
QUIT;
