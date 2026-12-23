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
B1 := function() local R; R := BaseRels(); Add(R, [[6,3],[6,12]]); return R; end;
V := [ ["base B1", []], ["g1sq", [[[1],[10,12]]]], ["g1sq+g3sq12", [[[1],[10,12]],[[3],[12]]]], ["g1sq+g3sq13", [[[1],[10,12]],[[3],[13]]]], ["g3sq12", [[[3],[12]]]], ["g2sq", [[[2],[8,12]]]], ["g2sq+g3sq12", [[[2],[8,12]],[[3],[12]]]] ];;
for v in V do
  R := B1();
  for ch in v[2] do k := PositionProperty(R, r -> r[1] = ch[1]); if k = fail then Add(R, ch); else R[k] := ch; fi; od;
  Print("V ", v[1], " ", Prof(R), "\n");
od;
QUIT;
