SizeScreen([2000, 12]);;
Try := function(extra)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[5]);
  SetPower(c, 2, g[6]);
  SetPower(c, 3, g[4]);
  SetPower(c, 4, g[11]);
  for p in extra do
    SetConjugate(c, p[1], p[2], g[p[1]] * g[p[3]]);
  od;
  if not IsConfluent(c) then return fail; fi;
  return GroupByRws(c);
end;
Inv := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), RankPGroup(G),
          Size(Omega(G, 2, 1))];
end;
Show := function(tag, P)
  local pc, M, N, im, inn;
  pc := Pcgs(P);
  M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
  N := Subgroup(P, pc{[3..13]});
  im := Inv(M); inn := Inv(N);
  Print(tag, " d=", RankPGroup(P), " |M|=", Size(M), " |N|=", Size(N),
        " PQ=", AbelianInvariants(P/M), "/", AbelianInvariants(P/N),
        " eq=", im = inn, " clP=", NilpotencyClassOfGroup(P),
        " |P'|=", Size(DerivedSubgroup(P)), "\n");
  Print("  M ", im, "\n  N ", inn, "\n");
end;
cands := [
  [[7, 3, 8], [8, 3, 12], [7, 4, 12], [9, 1, 10], [10, 1, 13], [9, 5, 13]],
  [[7, 3, 8], [8, 3, 12], [7, 4, 12], [9, 1, 10], [10, 1, 13], [9, 5, 13], [9, 2, 10], [10, 2, 12]],
  [[7, 3, 8], [8, 3, 12], [7, 4, 12], [10, 2, 9], [9, 2, 13], [10, 6, 13], [9, 1, 8], [8, 1, 12]],
  [[7, 3, 9], [9, 3, 12], [7, 4, 12], [8, 1, 10], [10, 1, 13], [8, 5, 13], [10, 2, 11]],
  [[7, 1, 8], [8, 1, 12], [7, 5, 12], [9, 2, 10], [10, 2, 13], [9, 6, 13], [7, 3, 11], [9, 3, 11]]
];
for i in [1..Length(cands)] do
  P := Try(cands[i]);
  if P = fail then Print("c", i, " fail\n"); else Show(Concatenation("c", String(i)), P); fi;
od;
Print("FIX2 done\n");
QUIT;
