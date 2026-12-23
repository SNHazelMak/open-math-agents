BaseRels := function()
  local R;
  R := [];
  Add(R, [[2,1],[2,8,9,11]]); Add(R, [[3,1],[3,8,11]]);
  Add(R, [[1],[10]]); Add(R, [[2],[8]]); Add(R, [[6],[12]]); Add(R, [[9],[12,13]]); Add(R, [[10],[12,13]]);
  Add(R, [[8,1],[8,12]]); Add(R, [[9,2],[9,13]]); Add(R, [[10,3],[10,12,13]]);
  Add(R, [[4,1],[4,8,10,11]]); Add(R, [[4,2],[4,11]]); Add(R, [[4,3],[4,8]]);
  Add(R, [[5,1],[5,12]]); Add(R, [[5,2],[5,13]]); Add(R, [[4],[5]]);
  Add(R, [[6,4],[6,7]]); Add(R, [[7,4],[7,12]]); Add(R, [[6,5],[6,12]]);
  Add(R, [[11,4],[11,13]]); Add(R, [[11,1],[11,13]]);
  return R;
end;
Build := function(R)
  local a, c, r, w;
  a := GeneratorsOfGroup(FreeGroup(13)); c := SingleCollector(a,2);
  for r in R do
    w := Product(List(r[2], k -> a[k]), One(a[1]));
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w); else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return c;
end;
Prof := function(R)
  local c, p, g, u, m, n, Gs, el, inv, res;
  c := Build(R);
  if not IsConfluent(c) then return fail; fi;
  p := GroupByRws(c); g := Pcgs(p);
  if Size(p) <> 8192 then return fail; fi;
  u := g{[6..13]};
  m := Subgroup(p, Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n := Subgroup(p, Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  if not (IsNormal(p,m) and IsNormal(p,n)) or not IsCyclic(p/m) or not IsElementaryAbelian(p/n) then return fail; fi;
  Gs := List([g[1]*g[4], g[2], g[3]], h -> ClosureGroup(n, h));
  inv := Filtered(AsList(p), x -> x^2 = One(p));
  res := [Number(inv, x -> x in m), Number(inv, x -> x in n), List(Gs, G -> Number(inv, x -> x in G and not x in n)), RankPGroup(p)];
  return res;
end;
Print("BASE ", Prof(BaseRels()), "\n");
subsets := Combinations([6..13]);;
cnt := 0;
for slot in [[3],[2]] do
for s in subsets do
  if slot = [2] then s2 := Concatenation([8], s); s2 := Filtered(Set(s2), k -> Number(Concatenation([8],s), j -> j = k) mod 2 = 1); else s2 := s; fi;
  R := BaseRels();
  k := PositionProperty(R, r -> r[1] = slot);
  if k = fail then Add(R, [slot, s2]); else R[k][2] := s2; fi;
  pr := Prof(R);
  if pr = fail then continue; fi;
  cnt := cnt + 1;
  if pr[1] = pr[2] or Length(Set(pr[3])) < 3 then Print("V ", slot, " ", s2, " ", pr, "\n"); fi;
od; od;
Print("valid ", cnt, "\n");
QUIT;
