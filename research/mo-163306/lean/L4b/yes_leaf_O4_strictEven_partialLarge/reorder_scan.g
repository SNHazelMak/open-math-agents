# x^2 and t^2 sit before the module, so both can act with order 4.
# 1=x 2=y 3=t 4=v 5=x^2 6=y^2 7..10 module 11..13 centre
SizeScreen([2000, 12]);;
Try := function(extra, v2)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[5]);
  SetPower(c, 2, g[6]);
  SetPower(c, 3, g[4]);
  if v2 <> 0 then SetPower(c, 4, g[v2]); fi;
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
  N := Subgroup(P, pc{Concatenation([3, 4], [7..13])});
  im := Inv(M); inn := Inv(N);
  Print(tag, " d=", RankPGroup(P), " |M|=", Size(M), " |N|=", Size(N),
        " PQ=", AbelianInvariants(P/M), "/", AbelianInvariants(P/N),
        " eq=", im = inn, "\n");
  Print("  M ", im, "\n  N ", inn, "\n");
end;
# t order-4 on 7 via 8; x order-4 on 9 via 10; squares of those actions in centre
base := [[7, 3, 8], [8, 3, 12], [7, 4, 12], [9, 1, 10], [10, 1, 13], [9, 5, 13]];
P := Try(base, 11);
if P = fail then Print("base fail\n"); else Show("base", P); fi;
# y also order-4 on 7
alts := [
  Concatenation(base, [[7, 2, 8], [8, 2, 11], [7, 6, 11]]),
  Concatenation(base, [[8, 2, 11], [10, 2, 11]]),
  Concatenation(base, [[9, 2, 11], [7, 2, 12]]),
  [[7, 3, 8], [8, 3, 12], [7, 4, 12], [9, 1, 8], [8, 1, 12], [9, 5, 12], [10, 2, 7], [7, 2, 13]],
  [[7, 3, 9], [9, 3, 12], [7, 4, 12], [8, 1, 10], [10, 1, 13], [8, 5, 13], [9, 2, 10], [10, 2, 11]]
];
for i in [1..Length(alts)] do
  P := Try(alts[i], 11);
  if P = fail then Print("a", i, " fail\n"); else Show(Concatenation("a", String(i)), P); fi;
od;
# small grid: which single order-4 pairs are confluent
Print("-- pairs --\n");
for tgt in [7, 8, 9, 10] do
  for mid in [7, 8, 9, 10, 11, 12] do
    if mid <= tgt then continue; fi;
    P := Try([[tgt, 1, mid], [mid, 1, 13], [tgt, 5, 13]], 0);
    if P <> fail then Print("x-ord4 ", tgt, " via ", mid, " ok\n"); fi;
    P := Try([[tgt, 3, mid], [mid, 3, 12], [tgt, 4, 12]], 0);
    if P <> fail then Print("t-ord4 ", tgt, " via ", mid, " ok\n"); fi;
  od;
od;
Print("REORDER done\n");
QUIT;
