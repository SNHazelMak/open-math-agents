# Tune the reordered skeleton with v^2=1: both sides class 3, exp 4, right quotients.
SizeScreen([2000, 12]);;
Build := function(extra)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[5]);
  SetPower(c, 2, g[6]);
  SetPower(c, 3, g[4]);
  SetConjugate(c, 7, 3, g[7] * g[8]);
  SetConjugate(c, 8, 3, g[8] * g[12]);
  SetConjugate(c, 7, 4, g[7] * g[12]);
  SetConjugate(c, 9, 1, g[9] * g[10]);
  SetConjugate(c, 10, 1, g[10] * g[13]);
  SetConjugate(c, 9, 5, g[9] * g[13]);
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
  local pc, M, N, im, inn, dist;
  pc := Pcgs(P);
  M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
  N := Subgroup(P, pc{[3..13]});
  im := Inv(M); inn := Inv(N);
  dist := Number([1..7], i -> im[i] <> inn[i]);
  if dist <= 3 then
    Print(tag, " dist=", dist, " d=", RankPGroup(P), " |P'|=", Size(DerivedSubgroup(P)), "\n");
    Print("  M ", im, "\n  N ", inn, "\n");
  fi;
  return dist;
end;
Print("seed dist ", Show("seed", Build([])), "\n");
best := 7;
for i in [6..13] do
  for j in [1, 2] do
    for z in [11, 12, 13] do
      P := Build([[i, j, z]]);
      if P <> fail then
        d := Show(Concatenation(String(i), "^", String(j), "*", String(z)), P);
        if d < best then best := d; fi;
      fi;
    od;
  od;
od;
# y order-4 attempts on a later generator
for tgt in [8, 10, 11] do
  for mid in [11, 12, 13] do
    if mid = tgt then continue; fi;
    P := Build([[tgt, 2, mid], [mid, 2, 11], [tgt, 6, 11]]);
    if P <> fail then
      Show(Concatenation("y4 ", String(tgt), " ", String(mid)), P);
    fi;
  od;
od;
Print("best single dist ", best, "\nTUNE done\n");
QUIT;
