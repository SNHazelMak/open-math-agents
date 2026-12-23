SizeScreen([4000,24]);
LoadPackage("smallgrp");
CDL := function(G)
  local subs, m, L;
  subs := Flat(List(ConjugacyClassesSubgroups(G), Elements));
  m := Maximum(List(subs, H -> Size(H)*Size(Centralizer(G,H))));
  L := Filtered(subs, H -> Size(H)*Size(Centralizer(G,H)) = m);
  return L;
end;
tested := 0;
fails := 0;
for id in [1..NumberSmallGroups(32)] do
  G := SmallGroup(32, id);
  if IsAbelian(G) then continue; fi;
  cd := CDL(G);
  for Y1 in cd do
    for Y2 in cd do
      tested := tested + 1;
      if Centralizer(G, Intersection(Y1, Y2)) <>
          ClosureGroup(Centralizer(G, Y1), Centralizer(G, Y2)) then
        fails := fails + 1;
        Print("PROD FAIL ", [32, id], "\n");
      fi;
    od;
  od;
od;
Print("prod_tested=", tested, " prod_fails=", fails, "\n");
QUIT;
