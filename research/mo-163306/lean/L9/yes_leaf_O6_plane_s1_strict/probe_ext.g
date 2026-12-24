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
Build := function(R, ngen)
  local a, c, r, w, one;
  a := GeneratorsOfGroup(FreeGroup(ngen));
  c := SingleCollector(a, 2); one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return GroupByRws(c);
end;
Finger := function(H)
  local inv;
  inv := Number(AsList(H), x -> Order(x) <= 2);
  return [Size(H), Size(DerivedSubgroup(H)), Size(Centre(H)), Exponent(H),
          AbelianInvariants(H), inv, NilpotencyClassOfGroup(H), Size(FrattiniSubgroup(H))];
end;
Show := function(tag, R)
  local p, g, u, M, N, Gs, i;
  if not IsConfluent(BuildCstand(R)) then Print(tag, " NOT CONFLUENT\n"); return; fi;
  p := Build(R, 14);
  g := Pcgs(p);
  u := g{[6..14]};
  M := Subgroup(p, Concatenation(u, [g[1], g[2]*g[5], g[3]]));
  N := Subgroup(p, Concatenation(u, [g[1]*g[2]*g[3], g[4]]));
  Gs := [ClosureGroup(N, g[1]*g[4]), ClosureGroup(N, g[2]), ClosureGroup(N, g[3])];
  Print(tag, " |P| ", Size(p), " d ", Length(MinimalGeneratingSet(p)),
        " PM ", StructureDescription(p/M), " PN ", StructureDescription(p/N), "\n");
  Print("  M ", Finger(M), "\n");
  Print("  N ", Finger(N), "\n");
  for i in [1..3] do Print("  G", i, " ", Finger(Gs[i]), "\n"); od;
end;
BuildCstand := function(R)
  local a, c, r, w, one;
  a := GeneratorsOfGroup(FreeGroup(14));
  c := SingleCollector(a, 2); one := One(a[1]);
  for r in R do
    if r[2] = [] then w := one; else w := Product(List(r[2], k -> a[k])); fi;
    if Length(r[1]) = 1 then SetPower(c, r[1][1], w);
    else SetConjugate(c, r[1][1], r[1][2], w); fi;
  od;
  return c;
end;
# E4: only g3^2 = g14
R4 := Patch(BaseRels(), [[3],[14]]);
# E4 + kernel cocycle g6^g3 = g6*g12 (the L4b equaliser)
R4c := Patch(R4, [[6,3],[6,12]]);
# E4 + g6^g3 = g6*g13
R4d := Patch(R4, [[6,3],[6,13]]);
# E4 + g6^g3 = g6*g12*g13
R4e := Patch(R4, [[6,3],[6,12,13]]);
# E7: all three squares times g14
R7 := Patch(BaseRels(), [[1],[10,14]]);
R7 := Patch(R7, [[2],[8,14]]);
R7 := Patch(R7, [[3],[14]]);
# E4 but g14 also multiplies the three z-commutators of the plane, symmetrically
R4z := Patch(R4, [[8,1],[8,12,14]]);
R4z := Patch(R4z, [[9,2],[9,13,14]]);
R4z := Patch(R4z, [[10,3],[10,12,13,14]]);
Show("E4", R4);
Show("E4c", R4c);
Show("E4d", R4d);
Show("E4e", R4e);
Show("E7", R7);
Show("E4z", R4z);
QUIT;
