# Family F1: P = X x| C4, X = Z[w]/16 (Eisenstein integers, w^2+w+1=0), t acting by u = 1+4w.
# sigma = multiplication by w commutes with u, so G1 ~= G2 ~= G3 (Lemma 3).
Candidate := function()
  local X, gx, U, auto, C, hom;
  X := AbelianGroup(IsPcGroup, [16, 16]);
  gx := IndependentGeneratorsOfAbelianGroup(X);
  U := [[1, -4], [4, -3]] mod 16;
  auto := GroupHomomorphismByImages(X, X, gx, List([1, 2], j -> gx[1]^U[1][j] * gx[2]^U[2][j]));
  C := CyclicGroup(IsPcGroup, 4);
  hom := GroupHomomorphismByImages(C, AutomorphismGroup(X), [MinimalGeneratingSet(C)[1]], [auto]);
  return SemidirectProduct(C, hom, X);
end;
