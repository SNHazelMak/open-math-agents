SizeScreen([2000, 12]);;
Try := function(spec)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[9]);
  SetPower(c, 2, g[10]);
  SetPower(c, 3, g[4]);
  if IsBound(spec.v2) then SetPower(c, 4, g[spec.v2]); fi;
  for p in spec.c do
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
  Print(tag, " |P|=", Size(P), " d=", RankPGroup(P),
        " |M|=", Size(M), " |N|=", Size(N), " eq=", im = inn,
        " vZN=", pc[4] in Centre(N), "\n");
  Print("  M ", im, "\n  N ", inn, "\n");
end;
specs := [
  rec(c := [[7, 3, 5], [5, 3, 12], [7, 4, 12]]),
  rec(c := [[7, 3, 5], [5, 3, 12], [7, 4, 12], [8, 3, 6], [6, 3, 13], [8, 4, 13]]),
  rec(c := [[7, 3, 5], [5, 3, 12], [7, 4, 12], [7, 1, 6], [6, 1, 13]]),
  rec(c := [[7, 3, 5], [5, 3, 12], [7, 4, 12], [8, 1, 6], [6, 1, 11], [8, 2, 5], [5, 2, 13]], v2 := 11),
  rec(c := [[7, 1, 5], [5, 1, 12], [8, 2, 6], [6, 2, 13], [7, 3, 8], [8, 3, 11]]),
  rec(c := [[5, 3, 12], [6, 3, 13], [7, 3, 5], [8, 3, 6], [7, 4, 12], [8, 4, 13],
            [7, 1, 6], [6, 1, 11], [8, 2, 5], [5, 2, 11]])
];
for i in [1..Length(specs)] do
  P := Try(specs[i]);
  if P = fail then Print("s", i, " fail\n"); else Show(Concatenation("s", String(i)), P); fi;
od;
Print("CLEAN done\n");
QUIT;
