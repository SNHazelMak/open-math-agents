# 13-generator class-3 skeleton with a free module.
# g1=x g2=y g3=t g4=v=t^2
# g5,g6,g7,g8 module in D; g9..g13 centre.
# Forced: t^x=t*g5, t^y=t*g6, g5^t=g5*g12, g6^t=g6*g13,
#          v^x=v*g12, v^y=v*g13, x^2=g9, y^2=g10, v^2=1.
SizeScreen([2000, 12]);;

Try := function(extra)
  local g, c, p, i, r;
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
    if p[1] = "c" then
      SetConjugate(c, p[2], p[3], g[p[2]] * g[p[4]]);
    else
      SetPower(c, p[2], g[p[3]]);
    fi;
  od;
  if not IsConfluent(c) then return fail; fi;
  r := GroupByRws(c);
  return r;
end;

Inv := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), RankPGroup(G),
          AbelianInvariants(DerivedSubgroup(G)), Size(Omega(G, 2, 1))];
end;

Show := function(tag, P)
  local pc, M, N, im, inn;
  pc := Pcgs(P);
  M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
  N := Subgroup(P, pc{[3..13]});
  im := Inv(M); inn := Inv(N);
  Print(tag, " |P|=", Size(P), " d=", RankPGroup(P),
        " cl=", NilpotencyClassOfGroup(P), " |P'|=", Size(DerivedSubgroup(P)),
        " |M|=", Size(M), " |N|=", Size(N), " eq=", im = inn, "\n");
  Print("  M ", im, "\n  N ", inn, "\n");
end;

# baseline
P := Try([]);
if P = fail then Print("baseline fail\n"); else Show("base", P); fi;

# x,y move the free module generators 7,8 into the centre
zs := [9, 10, 11, 12, 13];
n := 0; nhit := 0;
for zx in zs do
  for zy in zs do
    P := Try([["c", 7, 1, zx], ["c", 8, 2, zy]]);
    n := n + 1;
    if P <> fail then
      nhit := nhit + 1;
      Show(Concatenation("m78 ", String(zx), ",", String(zy)), P);
    fi;
  od;
od;
Print("module hits ", nhit, " / ", n, "\n");

# also let t move 7,8 and x,y move 5,6
extras := [
  [["c", 7, 3, 11], ["c", 8, 3, 11]],
  [["c", 7, 1, 11], ["c", 8, 1, 11], ["c", 7, 2, 12], ["c", 8, 2, 13]],
  [["c", 5, 1, 11], ["c", 6, 2, 11]],
  [["c", 7, 1, 11], ["c", 7, 2, 12], ["c", 8, 1, 12], ["c", 8, 2, 11], ["c", 7, 3, 13], ["c", 8, 3, 9]],
  [["c", 5, 2, 11], ["c", 6, 1, 11], ["c", 7, 1, 12], ["c", 8, 2, 13]],
  [["p", 5, 11], ["p", 6, 13], ["c", 7, 1, 11], ["c", 8, 2, 13]],
  [["c", 7, 1, 9], ["c", 8, 2, 10], ["c", 7, 3, 11], ["c", 8, 3, 11], ["c", 5, 1, 13], ["c", 6, 2, 13]]
];
for i in [1..Length(extras)] do
  P := Try(extras[i]);
  if P = fail then
    Print("extra ", i, " inconfluent\n");
  else
    Show(Concatenation("extra ", String(i)), P);
  fi;
od;
Print("FAM done\n");
QUIT;
