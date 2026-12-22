ORDERS := [729, 2187];
LoadPackage("autpgrp");
# independent re-check: d via Frattini index, class via LowerCentralSeries, Aut via AutPGrp
for n in ORDERS do
  fam := 0; pg := 0; prof := []; bad := 0;
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if Index(G, FrattiniSubgroup(G)) = 9 and Length(LowerCentralSeries(G)) - 1 >= 3
       and Size(Centre(G)) >= 9 then
      fam := fam + 1;
      r := AutomorphismGroupPGroup(G);
      s := r.size;
      if s = 3^LogInt(s,3) then
        pg := pg + 1; Add(prof, LogInt(s,3));
        if s <= n then bad := bad + 1; Print("BAD ", n, " ", i, " ", s, "\n"); fi;
        Print("PG3 ", n, " ", i, " ", s, " ratio ", s/n, " z ", AbelianInvariants(Centre(G)), "\n");
      else
        if s mod 3 <> 0 then Print("ODD ", n, " ", i, "\n"); fi;
      fi;
    fi;
  od;
  Print("COUNT ", n, " fam ", fam, " pg3 ", pg, " bad ", bad, " prof ", Collected(prof), "\n");
od;
Print("DONE\n");
QUIT;
