# (Z/16)^2 semidirect C4, C4 acting by M = [[1,4],[0,5]] (order 4); |P| = 1024, d(P) = 3.
Candidate := function()
  local R, I3, gens, i, T, M, G;
  R := ZmodnZ(16);
  I3 := IdentityMat(3, R);
  gens := [];
  for i in [1..2] do
    T := List(I3, ShallowCopy);
    T[i][3] := One(R);
    Add(gens, T);
  od;
  M := IdentityMat(3, R);
  M[1][1] := 1*One(R);
  M[1][2] := 4*One(R);
  M[2][1] := 0*One(R);
  M[2][2] := 5*One(R);
  Add(gens, M);
  G := Group(gens);
  return Image(IsomorphismPcGroup(G));
end;


