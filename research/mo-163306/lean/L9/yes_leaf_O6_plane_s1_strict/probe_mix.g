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
Patch := function(R, ch)
  local R2, k;
  R2 := StructuralCopy(R);
  for k in [1..Length(R2)] do
    if R2[k][1] = ch[1] then R2[k] := ch; return R2; fi;
  od;
  Add(R2, ch); return R2;
end;
Show := function(tag, R)
  local a, c, r, w, one, p, g, u, M, N, reps, inv, lines;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a, 2); one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  if not IsConfluent(c) then Print(tag, " FAIL\n"); return; fi;
  p := GroupByRws(c); g := Pcgs(p); u := g{[6..13]};
  M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
  N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  reps := [g[1]*g[4], g[2], g[3]];
  inv := function(H) return Number(AsList(H), x -> Order(x) <= 2); end;
  lines := List(reps, rr -> Number(AsList(N), x -> Order(rr*x) = 2));
  Print(tag, " inv ", inv(M), "/", inv(N), " lines ", lines,
        " ab ", AbelianInvariants(M), "/", AbelianInvariants(N),
        " omG ", List(reps, rr -> Size(Omega(ClosureGroup(N, rr), 2, 1))), "\n");
end;
R := BaseRels();
Show("base", R);
Show("coc", Patch(R, [[6,3],[6,12]]));
Show("sq12", Patch(R, [[3],[12]]));
Show("sq13", Patch(R, [[3],[13]]));
Show("sq12coc", Patch(Patch(R, [[3],[12]]), [[6,3],[6,12]]));
Show("sq13coc", Patch(Patch(R, [[3],[13]]), [[6,3],[6,13]]));
Show("bothcoc", Patch(Patch(R, [[6,3],[6,12]]), [[7,3],[7,13]]));
QUIT;
