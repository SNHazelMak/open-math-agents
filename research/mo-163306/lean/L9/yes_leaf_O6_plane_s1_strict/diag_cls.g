SizeScreen([4000, 24]);
BaseRels := function()
  local R;
  R := [];
  Add(R, [[2,1],[2,8,9,11]]); Add(R, [[3,1],[3,8,11]]);
  Add(R, [[1],[10]]); Add(R, [[2],[8]]); Add(R, [[6],[12]]);
  Add(R, [[9],[12,13]]); Add(R, [[10],[12,13]]);
  Add(R, [[8,1],[8,12]]); Add(R, [[9,2],[9,13]]); Add(R, [[10,3],[10,12,13]]);
  Add(R, [[4,1],[4,8,10,11]]); Add(R, [[4,2],[4,11]]); Add(R, [[4,3],[4,8]]);
  Add(R, [[5,1],[5,12]]); Add(R, [[5,2],[5,13]]); Add(R, [[4],[5]]);
  Add(R, [[6,4],[6,7]]); Add(R, [[7,4],[7,12]]); Add(R, [[6,5],[6,12]]);
  Add(R, [[11,4],[11,13]]); Add(R, [[11,1],[11,13]]);
  return R;
end;
Build := function(R)
  local a, c, r, w, one;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a, 2); one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return GroupByRws(c);
end;
Prof := function(H)
  return Collected(List(ConjugacyClasses(H), c -> [Order(Representative(c)), Size(c)]));
end;
p := Build(BaseRels());
g := Pcgs(p);
u := g{[6..13]};
M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
Gs := [ClosureGroup(N, g[1]*g[4]), ClosureGroup(N, g[2]), ClosureGroup(N, g[3])];
Print("M ", Prof(M), "\n");
Print("N ", Prof(N), "\n");
Print("G1 ", Prof(Gs[1]), "\n");
Print("G2 ", Prof(Gs[2]), "\n");
Print("G3 ", Prof(Gs[3]), "\n");
# also the other 13 invariants, compact
Inv13 := function(H)
  local Z, D;
  Z := Centre(H); D := DerivedSubgroup(H);
  return [AbelianInvariants(Z), List(LowerCentralSeries(H), Size), List(DerivedSeries(H), Size),
          Exponent(H), RankPGroup(H), AbelianInvariants(D), AbelianInvariants(FrattiniSubgroup(H)),
          List(UpperCentralSeries(H), Size), Size(Omega(H,2,1)), Size(Agemo(H,2,1)),
          AbelianInvariants(Centralizer(H, D))];
end;
Print("I13 M ", Inv13(M), "\n");
Print("I13 N ", Inv13(N), "\n");
Print("I13 G ", List(Gs, Inv13), "\n");
QUIT;
