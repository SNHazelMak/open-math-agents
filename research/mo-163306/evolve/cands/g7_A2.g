# Unitriangular group UT_4(Z/4), a class-3 2-group with three generators.
Candidate := function()
  local g7R, g7I, g7gens, g7i, g7j, g7T, g7G, g7Q;
  g7R := Integers mod 4;
  g7I := IdentityMat(4, g7R);
  g7gens := [];
  for g7i in [1..3] do
    g7j := g7i + 1;
    g7T := List(g7I, ShallowCopy);
    g7T[g7i][g7j] := One(g7R);
    Add(g7gens, g7T);
  od;
  g7T := List(g7I, ShallowCopy);
  g7T[1][3] := One(g7R);
  Add(g7gens, g7T);
  g7T := List(g7I, ShallowCopy);
  g7T[2][4] := One(g7R);
  Add(g7gens, g7T);
  g7T := List(g7I, ShallowCopy);
  g7T[1][4] := One(g7R);
  Add(g7gens, g7T);
  g7G := Group(g7gens);
  g7T := List(g7I, ShallowCopy);
  g7T[1][4] := 2 * One(g7R);
  g7Q := Subgroup(g7G, [g7T]);
  g7Q := NormalClosure(g7G, g7Q);
  return Image(IsomorphismPcGroup(g7G / g7Q));
end;
