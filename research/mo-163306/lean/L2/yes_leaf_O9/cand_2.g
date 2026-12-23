# t, l, x, y, t^2, b, c, w, a, u, z1, z2, z3; C=<b,...,z3>.
# Constant-rank two pencil on <w,a>, and [u,t] outside its image plane.
O9bMark := function()
  local g, col, rel, P, M, N;
  g := GeneratorsOfGroup(FreeGroup(13));
  col := SingleCollector(g, 2);
  SetPower(col, 1, g[5]);
  SetPower(col, 2, g[10]);
  SetPower(col, 3, g[7]);
  SetPower(col, 4, g[7]);
  for rel in [[2,1,6],[3,1,8,9],[4,1,7,8],[3,2,8],[4,2,9],[4,3,7],
              [5,2,10],[5,3,11],[5,4,12],[6,5,13],
              [6,1,10],[7,1,12],[9,1,11],[10,1,13],
              [6,2,13],[7,2,11],[8,3,11],[9,3,11,12],[8,4,12],[9,4,11]] do
    SetConjugate(col, rel[1], rel[2], g[rel[1]]*Product(g{rel{[3..Length(rel)]}}));
  od;
  Assert(0, IsConfluent(col));
  P := GroupByRws(col);
  g := Pcgs(P);
  M := Subgroup(P, g{[2,3,4,6,7,8,9,10,11,12,13]});
  N := Subgroup(P, g{[1,2,5,6,7,8,9,10,11,12,13]});
  return [P,M,N];
end;

Candidate := function()
  return O9bMark()[1];
end;
