# t, l, x, y, t^2, b, c, w, a, u, z1, z2, z3, z4.
# Put [l,t] in the fixed space of t^2; twist powers and cross commutators centrally.
O9dMark := function()
  local g, col, rel, P, M, N;
  g := GeneratorsOfGroup(FreeGroup(14));
  col := SingleCollector(g, 2);
  SetPower(col, 1, g[5]);
  SetPower(col, 2, g[9]*g[13]);
  SetPower(col, 3, g[14]);
  for rel in [[2,1,7],[3,1,7,9,13],[4,1,6,8,9],[3,2,9],[4,2,7,14],[4,3,7,14],
              [5,2,11,12],[5,3,11],[5,4,10,12],[6,5,11,12],
              [6,1,10],[7,1,11,12],[9,1,12],[10,1,11,12],
              [6,2,11,12],[7,2,12],[8,3,11],[8,4,12],[9,4,12]] do
    SetConjugate(col, rel[1], rel[2], g[rel[1]]*Product(g{rel{[3..Length(rel)]}}));
  od;
  Assert(0, IsConfluent(col));
  P := GroupByRws(col);
  g := Pcgs(P);
  M := Subgroup(P, g{[2,3,4,6,7,8,9,10,11,12,13,14]});
  N := Subgroup(P, g{[1,2,5,6,7,8,9,10,11,12,13,14]});
  return [P,M,N];
end;

Candidate := function()
  return O9dMark()[1];
end;
