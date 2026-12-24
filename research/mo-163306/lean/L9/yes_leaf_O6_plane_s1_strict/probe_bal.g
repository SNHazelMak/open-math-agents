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
Build := function(R)
  local a, c, r, w, one;
  a := GeneratorsOfGroup(FreeGroup(14));
  c := SingleCollector(a, 2); one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  if not IsConfluent(c) then return fail; fi;
  return GroupByRws(c);
end;
Show := function(tag, R)
  local p, g, u, M, N, Gs, inv, lines, i, r, nn;
  p := Build(R);
  if p = fail then Print(tag, " FAIL\n"); return; fi;
  g := Pcgs(p); u := g{[6..14]};
  M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
  N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  if Size(M) <> 4096 or Size(N) <> 4096 then
    Print(tag, " sizes ", Size(p), " ", Size(M), " ", Size(N), "\n"); return; fi;
  Gs := [ClosureGroup(N, g[1]*g[4]), ClosureGroup(N, g[2]), ClosureGroup(N, g[3])];
  inv := function(H) return Number(AsList(H), x -> Order(x) <= 2); end;
  lines := [];
  for i in [1..3] do
    nn := 0;
    for x in AsList(N) do if Order(Gs[i].1 * One(p)) = 0 then fi; od;
    Add(lines, Number(AsList(N), x -> Order(reps[i]*x) = 2));
  od;
end;
# fix the sloppy Show: rewrite cleanly below
Show := function(tag, R)
  local p, g, u, M, N, reps, inv, lines, i;
  p := Build(R);
  if p = fail then Print(tag, " FAIL\n"); return; fi;
  g := Pcgs(p); u := g{[6..14]};
  M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
  N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  reps := [g[1]*g[4], g[2], g[3]];
  inv := function(H) return Number(AsList(H), x -> Order(x) <= 2); end;
  lines := List(reps, r -> Number(AsList(N), x -> Order(r*x) = 2));
  Print(tag, " ab ", AbelianInvariants(M), "/", AbelianInvariants(N),
        " phi ", Size(FrattiniSubgroup(M)), "/", Size(FrattiniSubgroup(N)),
        " inv ", inv(M), "/", inv(N), " lines ", lines,
        " om ", Size(Omega(M,2,1)), "/", Size(Omega(N,2,1)), "\n");
end;
# base extension
R := Patch(BaseRels(), [[3],[14]]);
Show("E4", R);
# make an N-only square carry z: g4^2 = g5*z
Show("E4+g4", Patch(R, [[4],[5,14]]));
# shared deep squares carry z
Show("E4+g6", Patch(R, [[6],[12,14]]));
Show("E4+g9", Patch(R, [[9],[12,13,14]]));
Show("E4+g10", Patch(R, [[10],[12,13,14]]));
Show("E4+g7", Patch(R, [[7],[14]]));
Show("E4+g11", Patch(R, [[11],[14]]));
Show("E4+g5", Patch(R, [[5],[14]]));
Show("E4+g8", Patch(R, [[8],[14]]));
# E7 plus shared square
R7 := Patch(BaseRels(), [[1],[10,14]]);
R7 := Patch(R7, [[2],[8,14]]);
R7 := Patch(R7, [[3],[14]]);
Show("E7", R7);
Show("E7+g6", Patch(R7, [[6],[12,14]]));
Show("E7+g4", Patch(R7, [[4],[5,14]]));
Show("E7+g9", Patch(R7, [[9],[12,13,14]]));
Show("E7+g5", Patch(R7, [[5],[14]]));
QUIT;
