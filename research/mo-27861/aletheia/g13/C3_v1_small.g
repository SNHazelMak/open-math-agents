LoadPackage("autpgrp");
for n in [8,16,32,64,128,27,81,243,625,3125] do
  p := SmallestRootInt(n); if p=n then p:=n; fi;
  p := Factors(n)[1];
  cnt := 0; small := [];
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n,i);
    if not IsAbelian(G) then
      s := AutomorphismGroupPGroup(G).size;
      if s = p^LogInt(s,p) then
        cnt := cnt + 1;
        if s <= n then Add(small, [i, s, Length(AbelianInvariants(G)), NilpotencyClassOfGroup(G), Size(Centre(G))]); fi;
      fi;
    fi;
  od;
  Print("N ", n, " pAut ", cnt, " le ", small, "\n");
od;
Print("DONE\n");
QUIT;
