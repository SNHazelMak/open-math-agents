# UT_3(Z/32) modulo N = <I+16E_13, I+16E_23> (order 32^3/4 = 8192).
Candidate := function()
  local R, I, gens, i, j, T, G, N, NG;
  R := Integers mod 32;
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
  T := List(I, ShallowCopy); T[1][3] := 16*One(R);
  NG := List(I, ShallowCopy); NG[2][3] := 16*One(R);
  N := Subgroup(G, [T, NG]);
  return Image(IsomorphismPcGroup(G/N));
end;
