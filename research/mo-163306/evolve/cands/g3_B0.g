# Central extension of the order-2048 Heisenberg quotient by the involution
# exchanging the two horizontal generators.
Candidate := function()
  local R, I, gens, i, j, T, G, K, H, hg, A, C, c, AG, alpha;
  R := Integers mod 16;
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
  K := Subgroup(G, [gens[2]^8]);
  H := G/K;
  hg := GeneratorsOfGroup(H);
  A := GroupHomomorphismByImages(H, H, hg,
    [hg[3], hg[2]^-1, hg[1]]);
  C := Group((1,2));
  c := GeneratorsOfGroup(C)[1];
  AG := AutomorphismGroup(H);
  alpha := GroupHomomorphismByImages(C, AG, [c], [A]);
  return SemidirectProduct(C, alpha, H);
end;
