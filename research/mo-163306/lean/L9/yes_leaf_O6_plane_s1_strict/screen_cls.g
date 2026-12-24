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
Mk := function(R)
  local a, c, r, w, one, p, g, u, M, N;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a, 2); one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  if not IsConfluent(c) then return fail; fi;
  p := GroupByRws(c);
  if Size(p) <> 8192 then return fail; fi;
  g := Pcgs(p); u := g{[6..13]};
  M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
  N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  if Size(M) <> 2048 or Size(N) <> 2048 then return fail; fi;
  return [p, M, N, g];
end;
Inv := function(H) return Number(AsList(H), x -> Order(x) <= 2); end;
Prof := function(H)
  return Collected(List(ConjugacyClasses(H), c -> [Order(Representative(c)), Size(c)]));
end;
# single central tails on every legal slot, plus a few double tails on the known equaliser
zs := [ [12], [13], [12,13] ];
slots := [];
# existing relations: append a central factor deeper than the left generator
for r in BaseRels() do
  left := Maximum(r[1]);
  for z in zs do
    if Minimum(z) > left then Add(slots, [r[1], Concatenation(r[2], z)]); fi;
  od;
od;
# new conjugates of deep generators by the three lifts, tailed by centre
for j in [6,7,8,9,10,11] do
  for i in [1,2,3] do
    if j > i then
      for z in zs do
        if Minimum(z) > j then Add(slots, [[j,i], Concatenation([j], z)]); fi;
      od;
    fi;
  od;
od;
Print("slots ", Length(slots), "\n");
nconf := 0; neq := 0;
for s in slots do
  d := Mk(Patch(BaseRels(), s));
  if d = fail then continue; fi;
  nconf := nconf + 1;
  iM := Inv(d[2]); iN := Inv(d[3]);
  if iM <> iN then continue; fi;
  neq := neq + 1;
  pM := Prof(d[2]); pN := Prof(d[3]);
  Print("EQ ", s[1], " * ", s[2], " inv ", iM, " prof ", pM = pN, "\n");
  if pM = pN then Print("  PROFILE MATCH\n"); fi;
od;
Print("confluent ", nconf, " equal-inv ", neq, "\n");
QUIT;
