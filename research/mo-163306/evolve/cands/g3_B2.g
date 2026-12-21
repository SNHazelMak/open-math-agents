# UT_4 over Z/4, order 4^6=4096.
Candidate := function()
  local R, I, gens, i, j, T, G;
  R := Integers mod 4;
  I := IdentityMat(4, R);
  gens := [];
  for i in [1..3] do
    for j in [i+1..4] do
      T := List(I, ShallowCopy);
      T[i][j] := One(R);
      Add(gens, T);
    od;
  od;
  G := Group(gens);
  return Image(IsomorphismPcGroup(G));
end;
