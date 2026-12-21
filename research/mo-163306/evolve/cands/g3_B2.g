# UT_3 over Z/64 modulo a central subgroup.
Candidate := function()
  local R, I, gens, i, j, T, G, N;
  R := Integers mod 64;
  I := IdentityMat(3, R);
  gens := [];
  for i in [1..2] do
    for j in [i+1..3] do
      T := List(I, ShallowCopy);
      T[i][j] := One(R);
      Add(gens, T);
    od;
  od;
  G := Group(gens);
  N := Subgroup(G, [gens[2]^2]);
  return Image(IsomorphismPcGroup(G/N));
end;
