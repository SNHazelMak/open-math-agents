Candidate := function()
  local g4R, g4I, g4gens, g4i, g4j, g4T, g4U, g4G, g4N;
  g4R := Integers mod 64;
  g4I := IdentityMat(3, g4R);
  g4gens := [];
  for g4i in [1..2] do
    for g4j in [g4i+1..3] do
      g4T := List(g4I, ShallowCopy);
      g4T[g4i][g4j] := One(g4R);
      Add(g4gens, g4T);
    od;
  od;
  g4G := Group(g4gens);
  g4T := List(g4I, ShallowCopy);
  g4T[1][3] := 2*One(g4R);
  g4U := List(g4I, ShallowCopy);
  g4U[2][3] := 16*One(g4R);
  g4N := Subgroup(g4G, [g4T, g4U]);
  return Image(IsomorphismPcGroup(g4G/g4N));
end;
