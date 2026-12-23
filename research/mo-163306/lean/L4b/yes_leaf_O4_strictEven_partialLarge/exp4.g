SizeScreen([2000, 12]);;
Try := function(powers, conj)
  local g, c, p;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  for p in powers do SetPower(c, p[1], g[p[2]]); od;
  for p in conj do SetConjugate(c, p[1], p[2], g[p[1]] * g[p[3]]); od;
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
  Print(tag, " d=", RankPGroup(P), " PQ=", AbelianInvariants(P/M), "/",
        AbelianInvariants(P/N), " eq=", im = inn, " |P'|=",
        Size(DerivedSubgroup(P)), "\n  M ", im, "\n  N ", inn, "\n");
end;
# near-match but v^2 = 1 (omit power of g4)
P := Try([[1, 9], [2, 10], [3, 4]],
         [[3, 1, 5], [3, 2, 6], [5, 3, 12], [6, 3, 13], [4, 1, 12], [4, 2, 13],
          [7, 1, 9], [8, 2, 11]]);
if P = fail then Print("nm fail\n"); else Show("nm-v2=1", P); fi;
# c1 with v^2=1
P := Try([[1, 5], [2, 6], [3, 4]],
         [[7, 3, 8], [8, 3, 12], [7, 4, 12], [9, 1, 10], [10, 1, 13], [9, 5, 13]]);
if P = fail then Print("c1 fail\n"); else Show("c1-v2=1", P); fi;
# both squares trivial, t^4=1, symmetric order-2 actions
P := Try([[3, 4]],
         [[7, 3, 12], [8, 3, 13], [7, 1, 12], [8, 2, 13], [9, 1, 11], [10, 2, 11]]);
if P = fail then Print("sym fail\n"); else Show("sym", P); fi;
Print("EXP4 done\n");
QUIT;
