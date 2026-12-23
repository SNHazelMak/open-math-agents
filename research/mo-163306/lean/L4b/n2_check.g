SizeScreen([4000,24]);
LoadPackage("smallgrp");
CDL := function(G)
  local subs, m, L;
  subs := Flat(List(ConjugacyClassesSubgroups(G), Elements));
  m := Maximum(List(subs, H -> Size(H)*Size(Centralizer(G,H))));
  L := Filtered(subs, H -> Size(H)*Size(Centralizer(G,H)) = m);
  return rec(m:=m, L:=L);
end;
tested := 0; fails := 0;
for n in [32, 64] do
 for id in [1..NumberSmallGroups(n)] do
  if n = 64 and id mod 7 <> 0 then continue; fi;
  G := SmallGroup(n,id);
  if IsAbelian(G) then continue; fi;
  cg := CDL(G);
  for XM in MaximalSubgroups(G) do
    cx := CDL(XM);
    if cx.m <> cg.m then continue; fi;
    tested := tested + 1;
    restr := Filtered(cg.L, Y -> IsSubset(XM,Y) and IsSubset(XM, Centralizer(G,Y)));
    if Set(restr) <> Set(cx.L) then fails := fails + 1; Print("FAIL ", [n,id], "\n"); fi;
    # meet/join closure in CD(G)
  od;
  for Y1 in cg.L do for Y2 in cg.L do
    if not (ClosureGroup(Y1,Y2) in cg.L and Intersection(Y1,Y2) in cg.L) then fails := fails+1; Print("LATTICE FAIL ",[n,id],"\n"); fi;
  od; od;
 od;
od;
Print("tested=", tested, " fails=", fails, "\n");
QUIT;
