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
BuildC := function(R)
  local a, c, r, w, one;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a, 2);
  one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return c;
end;
# words as exponent masks on a given support, returned as increasing index lists
Words := function(supp)
  local n, out, m, w, b, i;
  n := Length(supp);
  out := [];
  for m in [0..2^n-1] do
    w := [];
    for b in [1..n] do
      if Int(m / 2^(b-1)) mod 2 = 1 then Add(w, supp[b]); fi;
    od;
    Add(out, w);
  od;
  return out;
end;
LineBits := function(p, g, N, r)
  local s0, e0, vary, hit, nn, x, s, e, k;
  s0 := r^2;
  e0 := ExponentsOfPcElement(g, s0);
  vary := List([1..13], x -> 0);
  hit := false;
  nn := 0;
  for x in AsList(N) do
    s := (r*x)^2;
    e := ExponentsOfPcElement(g, s);
    for k in [1..13] do
      if e[k] <> e0[k] then vary[k] := 1; fi;
    od;
    if s = One(p) then hit := true; nn := nn + 1; fi;
  od;
  return [e0, vary, nn];
end;
Try := function(tag, R)
  local c, p, g, u, N, reps, bits, i;
  c := BuildC(R);
  if not IsConfluent(c) then return; fi;
  p := GroupByRws(c);
  if Size(p) <> 8192 then
    Print("SIZE ", tag, " ", Size(p), "\n");
    return;
  fi;
  g := Pcgs(p);
  u := g{[6..13]};
  N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  if Index(p, N) <> 4 then
    Print("INDEX ", tag, " ", Index(p, N), "\n");
    return;
  fi;
  reps := [g[1]*g[4], g[2], g[3]];
  bits := [];
  for i in [1..3] do Add(bits, LineBits(p, g, N, reps[i])[3]); od;
  Print("OK ", tag, " lines ", bits, "\n");
end;
# Family T: vary the line-2 commutator tails and the square of g2.
ntry := 0;
for w42 in Words([8,10,12,13]) do
  for w52 in Words([8,12,13]) do
    for kill8 in [false, true] do
      for z in Words([12,13]) do
        R := BaseRels();
        R := Patch(R, [[4,2], Concatenation([4], SortedList(Concatenation([11], w42)))]);
        R := Patch(R, [[5,2], Concatenation([5], SortedList(Concatenation([13], w52)))]);
        if kill8 then
          R := Patch(R, [[2], z]);
        else
          R := Patch(R, [[2], Concatenation([8], z)]);
        fi;
        ntry := ntry + 1;
        Try(Concatenation("T", String(ntry)), R);
      od;
    od;
  od;
od;
Print("tried T ", ntry, "\n");
# Family U: square of g3 outside the old image, tails of (4,3) and (10,3)
ntry := 0;
for w3 in Words([8,10,12,13]) do
  for w43 in Words([12,13]) do
    R := BaseRels();
    R := Patch(R, [[3], w3]);
    R := Patch(R, [[4,3], Concatenation([4], SortedList(Concatenation([8], w43)))]);
    ntry := ntry + 1;
    Try(Concatenation("U", String(ntry)), R);
  od;
od;
Print("tried U ", ntry, "\n");
# Family V: make g1^2 lose g10, and add g10 into a moved tail of g1 on g4 or g5
ntry := 0;
for w1 in Words([12,13]) do
  for extra in Words([12,13]) do
    R := BaseRels();
    R := Patch(R, [[1], Concatenation(w1)]); # no g10
    R := Patch(R, [[4,1], Concatenation([4], SortedList(Concatenation([8,11], extra)))]);
    ntry := ntry + 1;
    Try(Concatenation("V", String(ntry)), R);
  od;
od;
Print("tried V ", ntry, "\n");
QUIT;
