SizeScreen([2000, 12]);;
Base := function(extra)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[9]);
  SetPower(c, 2, g[10]);
  SetPower(c, 3, g[4]);
  SetConjugate(c, 7, 3, g[7] * g[5]);
  SetConjugate(c, 5, 3, g[5] * g[12]);
  SetConjugate(c, 7, 4, g[7] * g[12]);
  SetConjugate(c, 8, 3, g[8] * g[6]);
  SetConjugate(c, 6, 3, g[6] * g[13]);
  SetConjugate(c, 8, 4, g[8] * g[13]);
  for p in extra do
    SetConjugate(c, p[1], p[2], g[p[1]] * g[p[3]]);
  od;
  if not IsConfluent(c) then return fail; fi;
  return GroupByRws(c);
end;
Inv := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), RankPGroup(G)];
end;
ok := [];
for i in [5..13] do
  for j in [1, 2] do
    for z in [5, 6, 7, 8, 11, 12, 13] do
      if z = i then continue; fi;
      P := Base([[i, j, z]]);
      if P <> fail then
        Add(ok, [i, j, z]);
      fi;
    od;
  od;
od;
Print("single ok ", Length(ok), " ", ok, "\n");
# combine up to 4 of the ok relations, sample pairs and triples
Show := function(tag, extra)
  local P, pc, M, N;
  P := Base(extra);
  if P = fail then return; fi;
  pc := Pcgs(P);
  M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
  N := Subgroup(P, pc{[3..13]});
  if Inv(M) = Inv(N) then
    Print("MATCH ", tag, " ", Inv(M), "\n");
  else
    Print(tag, "\n  M ", Inv(M), "\n  N ", Inv(N), "\n");
  fi;
end;
if Length(ok) > 0 and Length(ok) <= 40 then
  for a in ok do
    Show(String(a), [a]);
  od;
fi;
Print("S2ACT done\n");
QUIT;
