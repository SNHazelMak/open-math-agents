# (Z/16)^2 semidirect C4 with C4 acting by M = I + 4*E12 (order 4); d(P)=3 since A/2A has rank 2.
Candidate := function()
  local R, I3, gens, i, T, M, G, P;
  R := ZmodnZ(16);
  I3 := IdentityMat(3, R);
  gens := [];
  for i in [1..2] do
    T := List(I3, ShallowCopy);
    T[i][3] := One(R);
    Add(gens, T);
  od;
  M := IdentityMat(3, R);
  M[1][2] := 4*One(R);
  Add(gens, M);
  G := Group(gens);
  P := Image(IsomorphismPcGroup(G));
  return P;
end;
