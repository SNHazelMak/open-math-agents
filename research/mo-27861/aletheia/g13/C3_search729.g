pref := 0;
pa := 0;
same := 0;
ret := 0;
Print("RANGE ", lo, " ", hi, "\n");
for i in [lo..hi] do
  G := SmallGroup(729, i);
  if NilpotencyClassOfGroup(G) >= 3 and Size(Centre(G)) >= 9 then
    pref := pref + 1;
    A := AutomorphismGroup(G);
    if IsPGroup(A) and PrimePGroup(A) = 3 then
      pa := pa + 1;
      Print("PG3 ", i, " z ", AbelianInvariants(Centre(G)),
            " d ", Length(AbelianInvariants(G)),
            " aut ", Size(A), " class ", NilpotencyClassOfGroup(A), "\n");
      if Size(A) = 729 then
        same := same + 1;
        iso1 := IsomorphismGroups(A, G);
        if iso1 = fail then
          B := AutomorphismGroup(A);
          Print("SAME ", i, " noniso zAut ", AbelianInvariants(Centre(A)),
                " aut2 ", Size(B), " return ",
                IsomorphismGroups(B, G) <> fail, "\n");
          if IsomorphismGroups(B, G) <> fail then
            ret := ret + 1;
          fi;
        fi;
      fi;
    fi;
  fi;
od;
Print("SUMMARY ", pref, " ", pa, " ", same, " ", ret, "\n");
QUIT;
