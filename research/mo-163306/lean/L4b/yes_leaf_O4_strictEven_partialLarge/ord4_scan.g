# Order-4 actions: x and t move the module by noncentral elements,
# so x^2 and t^2 are not central. g1=x g2=y g3=t g4=v
# module g5..g8, centre g9..g13.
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
  Print(tag, " d=", RankPGroup(P), " cl=", NilpotencyClassOfGroup(P),
        " |P'|=", Size(DerivedSubgroup(P)), " eq=", im = inn, "\n");
  Print("  M ", im, "\n  N ", inn, "\n");
end;

# t acts with order 4 on g7 via g5; x acts with order 4 on g8 via g6 or g7.
cands := [
  [[7, 3, 5], [8, 1, 6]],
  [[7, 3, 5], [8, 3, 6], [7, 1, 6], [8, 2, 5]],
  [[7, 3, 5], [8, 3, 6], [5, 1, 11], [6, 2, 11]],
  [[7, 1, 5], [8, 2, 6], [5, 1, 12], [6, 2, 13]],
  [[7, 3, 5], [5, 1, 11], [7, 1, 6], [6, 1, 12]],
  [[7, 3, 5], [8, 3, 6], [7, 1, 8], [8, 1, 11], [7, 2, 6], [8, 2, 13]],
  [[7, 4, 12], [8, 4, 13], [7, 1, 11], [8, 2, 11]],
  [[7, 3, 5], [8, 3, 5], [7, 1, 6], [8, 2, 6], [6, 1, 12], [6, 2, 13]],
  [[7, 3, 8], [8, 3, 12], [7, 1, 8], [8, 1, 11], [7, 2, 5], [5, 2, 13]]
];
for i in [1..Length(cands)] do
  P := Try(cands[i]);
  if P = fail then
    Print("c", i, " inconfluent\n");
  else
    Show(Concatenation("c", String(i)), P);
  fi;
od;

# systematic: one order-4 pair
Print("-- grid --\n");
for a in [5, 6, 7, 8] do
  for b in [5, 6, 7, 8] do
    if a = b then continue; fi;
    P := Try([[a, 3, b], [b, 3, 12], [a, 1, b], [b, 1, 13]]);
    if P <> fail then
      Show(Concatenation("g ", String(a), " ", String(b)), P);
    fi;
  od;
od;
Print("ORD4 done\n");
QUIT;
