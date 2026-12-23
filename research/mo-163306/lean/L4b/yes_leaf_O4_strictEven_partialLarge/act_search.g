# Search consistent actions on the Case-2 skeleton.
# x,y,t,v outside D; D = <g5..g13>. Report M/N invariant distance.
SizeScreen([2000, 16]);;

Build := function(pow, conj)
  local g, c, p, i;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[5]);
  SetPower(c, 2, g[6]);
  SetPower(c, 3, g[4]);
  SetPower(c, 4, g[11]);
  SetConjugate(c, 3, 1, g[3] * g[7]);
  SetConjugate(c, 3, 2, g[3] * g[8]);
  SetConjugate(c, 4, 1, g[4] * g[9]);
  SetConjugate(c, 4, 2, g[4] * g[10]);
  SetConjugate(c, 7, 3, g[7] * g[9]);
  SetConjugate(c, 8, 3, g[8] * g[10]);
  for p in pow do
    SetPower(c, p[1], g[p[2]]);
  od;
  for p in conj do
    SetConjugate(c, p[1], p[2], g[p[1]] * g[p[3]]);
  od;
  return CALL_WITH_CATCH(function() return GroupByRws(c); end, []);
end;

Cheap := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), RankPGroup(G),
          Size(Omega(G, 2, 1))];
end;

Report := function(tag, P)
  local pc, D, M, N, im, inn, d;
  pc := Pcgs(P);
  D := Subgroup(P, pc{[5..13]});
  M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
  N := Subgroup(P, pc{[3..13]});
  if Size(M) <> 2048 or Size(N) <> 2048 then
    Print("COLLAPSE ", tag, " |M| ", Size(M), " |N| ", Size(N), "\n");
    return;
  fi;
  im := Cheap(M); inn := Cheap(N);
  d := RankPGroup(P);
  Print(tag, " d=", d, " clP=", NilpotencyClassOfGroup(P),
        " |P'|=", Size(DerivedSubgroup(P)),
        " match=", im = inn, "\n  M ", im, "\n  N ", inn, "\n");
end;

# Family: x,y move two D-generators into the centre {11,12,13}, and optionally square them.
cent := [11, 12, 13];
targets := [5, 6, 7, 8, 9, 10];
n := 0;
for a in targets do
  for b in targets do
    if a = b then continue; fi;
    for za in cent do
      for zb in cent do
        n := n + 1;
        r := Build([], [[a, 1, za], [b, 2, zb]]);
        if r[1] = true then
          Report(Concatenation("xy ", String(a), ",", String(b), "->", String(za), ",", String(zb)), r[2]);
        fi;
        if n mod 40 = 0 then Print("# tried ", n, "\n"); fi;
      od;
    od;
  od;
od;
Print("SEARCH1 done tried ", n, "\n");
QUIT;
