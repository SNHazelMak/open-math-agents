# UT_3(Z/64) modulo N = <I+8E_13, I+8E_23> (order 2^18/2^6 = 2^12).
Candidate := function()
  local R, I, gens, i, j, T, G, N, NG, NG2;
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
  T := List(I, ShallowCopy); T[1][3] := 8*One(R);
  NG := List(I, ShallowCopy); NG[2][3] := 8*One(R);
  N := Subgroup(G, [T, NG]);
  return Image(IsomorphismPcGroup(G/N));
end;
