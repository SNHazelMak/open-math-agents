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
  return GroupByRws(c);
end;
ScanQ := function(tag, R)
  local p, g, z, els, K, Q, gens, M, N, Gi, inv, i, x, reps, nn, iso;
  p := Build(R);
  g := Pcgs(p);
  z := Centre(p);
  Print(tag, " |Z| ", Size(z), " abZ ", AbelianInvariants(z), "\n");
  els := Filtered(AsList(z), x -> Order(x) = 2);
  Print("  central involutions ", Length(els), "\n");
  i := 0;
  for x in els do
    i := i + 1;
    K := Subgroup(p, [x]);
    Q := p/K;
    gens := List(g, t -> Image(NaturalHomomorphismByNormalSubgroup(p, K), t));
    # rebuild kernels from images of the same generators
    u := gens{[6..14]};
    M := Subgroup(Q, Concatenation(u, [gens[1], gens[2]*gens[5], gens[3]]));
    N := Subgroup(Q, Concatenation(u, [gens[1]*gens[2]*gens[3], gens[4]]));
    if Size(Q) <> 8192 or Index(Q, M) <> 4 or Index(Q, N) <> 4 then
      Print("  K", i, " bad sizes ", Size(Q), " ", Size(M), " ", Size(N), "\n");
      continue;
    fi;
    if not IsCyclic(Q/M) or not IsElementaryAbelian(Q/N) then
      Print("  K", i, " bad quotients\n");
      continue;
    fi;
    inv := function(H) return Number(AsList(H), y -> Order(y) <= 2); end;
    reps := [gens[1]*gens[4], gens[2], gens[3]];
    nn := [];
    for r in reps do
      Add(nn, Number(AsList(N), y -> Order(r*y) = 2));
    od;
    Print("  K", i, " exp ", ExponentsOfPcElement(g, x),
          " invM ", inv(M), " invN ", inv(N), " lines ", nn,
          " abM ", AbelianInvariants(M), " abN ", AbelianInvariants(N),
          " phiM ", Size(FrattiniSubgroup(M)), " phiN ", Size(FrattiniSubgroup(N)), "\n");
  od;
end;
R4 := Patch(BaseRels(), [[3],[14]]);
R7 := Patch(BaseRels(), [[1],[10,14]]);
R7 := Patch(R7, [[2],[8,14]]);
R7 := Patch(R7, [[3],[14]]);
ScanQ("E4", R4);
ScanQ("E7", R7);
QUIT;
