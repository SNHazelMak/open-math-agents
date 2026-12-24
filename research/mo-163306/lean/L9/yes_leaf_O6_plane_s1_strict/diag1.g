SizeScreen([4000, 24]);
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
Mk := function(R)
  local c, p, g, u, m, n;
  c := BuildC(R, 13);
  if not IsConfluent(c) then return fail; fi;
  p := GroupByRws(c);
  if Size(p) <> 8192 then return fail; fi;
  g := Pcgs(p);
  u := g{[6..13]};
  m := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
  n := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  return [p, m, n, g];
end;
InvCount := function(H)
  return Number(AsList(H), x -> Order(x) <= 2);
end;
LineInvs := function(d)
  local P, N, g, reps, r, cnt, nn;
  P := d[1]; N := d[3]; g := d[4];
  reps := [g[1]*g[4], g[2], g[3]];
  cnt := [];
  for r in reps do
    nn := 0;
    for x in AsList(N) do
      if Order(r*x) = 2 then nn := nn + 1; fi;
    od;
    Add(cnt, nn);
  od;
  return cnt;
end;
d := Mk(BaseRels());
if d = fail then
  Print("BASE FAIL\n");
else
P := d[1]; M := d[2]; N := d[3]; g := d[4];
Print("SIZE ", Size(P), " d ", Length(MinimalGeneratingSet(P)), " class ", NilpotencyClassOfGroup(P), "\n");
Print("PM ", StructureDescription(P/M), " PN ", StructureDescription(P/N), "\n");
Print("normalM ", IsNormal(P,M), " normalN ", IsNormal(P,N), " |M| ", Size(M), " |N| ", Size(N), " |D| ", Size(Intersection(M,N)), "\n");
Print("M' ", Size(DerivedSubgroup(M)), " N' ", Size(DerivedSubgroup(N)), " P' ", Size(DerivedSubgroup(P)), "\n");
Print("expM ", Exponent(M), " expN ", Exponent(N), " expP ", Exponent(P), "\n");
Print("abM ", AbelianInvariants(M), " abN ", AbelianInvariants(N), "\n");
Print("invM ", InvCount(M), " invN ", InvCount(N), " invP ", InvCount(P), "\n");
Print("lines ", LineInvs(d), "\n");
Print("squares ");
for i in [1..13] do Print(i, ":", ExponentsOfPcElement(g, g[i]^2), " "); od;
Print("\n");
Print("centre order ", Size(Centre(P)), " phi ", Size(FrattiniSubgroup(P)), "\n");
# which deep generators are moved by each top generator
for i in [1..5] do
  Print("moved-by-", i, " ");
  for j in [i+1..13] do
    if g[j]^g[i] <> g[j] then
      Print(j, ":", ExponentsOfPcElement(g, g[j]^-1 * (g[j]^g[i])), " ");
    fi;
  od;
  Print("\n");
od;
fi;
QUIT;
