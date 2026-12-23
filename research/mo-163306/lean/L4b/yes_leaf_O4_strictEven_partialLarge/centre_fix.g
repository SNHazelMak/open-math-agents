# Mutate the near-match m78 9,11 so that v is not central in N.
SizeScreen([2000, 12]);;
Try := function(extra)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[9]);
  SetPower(c, 2, g[10]);
  SetPower(c, 3, g[4]);
  SetConjugate(c, 3, 1, g[3] * g[5]);
  SetConjugate(c, 3, 2, g[3] * g[6]);
  SetConjugate(c, 5, 3, g[5] * g[12]);
  SetConjugate(c, 6, 3, g[6] * g[13]);
  SetConjugate(c, 4, 1, g[4] * g[12]);
  SetConjugate(c, 4, 2, g[4] * g[13]);
  SetConjugate(c, 7, 1, g[7] * g[9]);
  SetConjugate(c, 8, 2, g[8] * g[11]);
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
  local pc, M, N, im, inn, v;
  pc := Pcgs(P);
  M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
  N := Subgroup(P, pc{[3..13]});
  im := Inv(M); inn := Inv(N);
  v := pc[4];
  Print(tag, " d=", RankPGroup(P), " eq=", im = inn,
        " vInZN=", v in Centre(N), " vInZM=", v in Centre(M), "\n");
  Print("  M ", im, "\n  N ", inn, "\n");
end;
P := Try([]);
Show("seed", P);
n := 0;
for i in [5, 6, 7, 8, 9, 10, 11, 12, 13] do
  for z in [9, 11, 12, 13] do
    P := Try([[i, 4, z]]);
    n := n + 1;
    if P <> fail then
      Show(Concatenation("v*", String(i), "->", String(z)), P);
    fi;
  od;
od;
Print("tried ", n, "\n");
# also t moves g7 by a module element, which forces v to move g7
for src in [5, 6, 8] do
  P := Try([[7, 3, src]]);
  if P = fail then
    Print("t7*", src, " fail\n");
  else
    Show(Concatenation("t7*", String(src)), P);
  fi;
od;
Print("FIX done\n");
QUIT;
