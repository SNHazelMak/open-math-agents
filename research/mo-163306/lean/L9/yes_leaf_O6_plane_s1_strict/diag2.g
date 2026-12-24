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
c := BuildC(BaseRels(), 13);
p := GroupByRws(c);
g := Pcgs(p);
u := g{[6..13]};
N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
reps := [g[1]*g[4], g[2], g[3]];
# sample a transversal of a small subgroup to see invariant square coordinates
# full scan of N is 2048; record OR of differences from the identity-coset square
i := 0;
for r in reps do
  i := i + 1;
  s0 := r^2;
  e0 := ExponentsOfPcElement(g, s0);
  vary := List([1..13], x -> 0);
  hit1 := false;
  nn := 0;
  for x in AsList(N) do
    s := (r*x)^2;
    e := ExponentsOfPcElement(g, s);
    for k in [1..13] do
      if e[k] <> e0[k] then vary[k] := 1; fi;
    od;
    if s = One(p) then hit1 := true; nn := nn + 1; fi;
  od;
  Print("LINE ", i, " sq0 ", e0, " vary ", vary, " hit1 ", hit1, " ninv ", nn, "\n");
od;
# also squares inside N and M to see the 128 vs 192 gap source
M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
Print("D size ", Size(Intersection(M,N)), "\n");
Print("Z ", AbelianInvariants(Centre(p)), " ZM ", AbelianInvariants(Centre(M)), " ZN ", AbelianInvariants(Centre(N)), "\n");
Print("Omega1 sizes M N P ", Size(Subgroup(p, Filtered(AsList(M), x -> Order(x)=2))), " ",
  Size(Subgroup(p, Filtered(AsList(N), x -> Order(x)=2))), " ",
  Size(Subgroup(p, Filtered(AsList(p), x -> Order(x)=2))), "\n");
QUIT;
