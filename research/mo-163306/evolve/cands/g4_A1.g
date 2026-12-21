# UT_3(Z/32) modulo N = normal closure of <I+16E_13, I+8E_23> (order 2048, exponent 32, class 2).
Candidate := function()
  local R, I, gens, i, j, T, G, N, A, B;
  R := ZmodnZ(32);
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
  A := List(I, ShallowCopy); A[1][3] := 16*One(R);
  B := List(I, ShallowCopy); B[2][3] := 8*One(R);
  N := NormalClosure(G, Subgroup(G, [A, B]));
  return Image(IsomorphismPcGroup(G/N));
end;
