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
  Add(R2, ch);
  return R2;
end;
BuildC := function(R, ngen)
  local a, c, r, w, one;
  a := GeneratorsOfGroup(FreeGroup(ngen));
  c := SingleCollector(a, 2);
  one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return c;
end;
Words := function(supp)
  local n, out, m, w, b;
  n := Length(supp); out := [];
  for m in [0..2^n-1] do
    w := [];
    for b in [1..n] do
      if Int(m / 2^(b-1)) mod 2 = 1 then Add(w, supp[b]); fi;
    od;
    Add(out, w);
  od;
  return out;
end;
Report := function(tag, R, ngen)
  local c, p, g, u, N, reps, nn, i, r, x;
  c := BuildC(R, ngen);
  if not IsConfluent(c) then return; fi;
  p := GroupByRws(c);
  g := Pcgs(p);
  if ngen = 13 then
    u := g{[6..13]};
    N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
    reps := [g[1]*g[4], g[2], g[3]];
  else
    u := g{[6..14]};
    N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
    reps := [g[1]*g[4], g[2], g[3]];
  fi;
  if Index(p, N) <> 4 or Size(p) <> 2^ngen then
    Print("BAD ", tag, " size ", Size(p), " index ", Index(p, N), "\n");
    return;
  fi;
  nn := [];
  for i in [1..3] do
    r := 0;
    for x in AsList(N) do
      if (reps[i]*x)^2 = One(p) then r := r + 1; fi;
    od;
    Add(nn, r);
  od;
  Print("OK ", tag, " lines ", nn, " |P| ", Size(p), "\n");
end;
Print("## g3^2 outside the old square image\n");
for w in Words([6,7,9,11]) do
  if w = [] then continue; fi;
  Report(Concatenation("S3", String(w)), Patch(BaseRels(), [[3], w]), 13);
od;
Print("## g2^2 drops g8, g2^g1 drops factors\n");
for drop in Words([8,9,11]) do
  tail := Difference([8,9,11], drop);
  for sq in [ [], [6], [7], [12], [8], [8,12] ] do
    R := Patch(BaseRels(), [[2,1], Concatenation([2], tail)]);
    R := Patch(R, [[2], sq]);
    Report(Concatenation("S2", String(tail), "sq", String(sq)), R, 13);
  od;
od;
Print("## central extension: g14 central, twist the three squares\n");
ExtR := function(mask)
  local R, i, bit;
  R := BaseRels();
  # g14 is central (no conjugates). Twist squares of 1,2,3 by g14 according to mask bits.
  for i in [1..3] do
    bit := Int(mask / 2^(i-1)) mod 2;
    if bit = 1 then
      if i = 1 then R := Patch(R, [[1], [10,14]]);
      elif i = 2 then R := Patch(R, [[2], [8,14]]);
      else R := Patch(R, [[3], [14]]); fi;
    fi;
  od;
  return R;
end;
for mask in [1..7] do
  Report(Concatenation("E", String(mask)), ExtR(mask), 14);
od;
Print("DONE\n");
QUIT;
