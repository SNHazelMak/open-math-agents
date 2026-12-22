pref := 0;
pa := 0;
same := 0;
Print("RANGE ", lo, " ", hi, "\n");
for i in [lo..hi] do
  G := SmallGroup(2187, i);
  if NilpotencyClassOfGroup(G) >= 3 and Size(Centre(G)) >= 9 then
    pref := pref + 1;
    A := AutomorphismGroup(G);
    if IsPGroup(A) and PrimePGroup(A) = 3 then
      pa := pa + 1;
      Print("PG3 ", i, " z ", AbelianInvariants(Centre(G)),
            " d ", Length(AbelianInvariants(G)),
            " aut ", Size(A), " class ", NilpotencyClassOfGroup(A), "\n");
      if Size(A) = 2187 then
        same := same + 1;
        B := AutomorphismGroup(A);
        Print("SAME ", i, " iso1 ", IsomorphismGroups(A, G) <> fail,
              " aut2 ", Size(B), " return ",
              IsomorphismGroups(B, G) <> fail, "\n");
      fi;
    fi;
  fi;
od;
Print("SUMMARY ", pref, " ", pa, " ", same, "\n");
QUIT;
