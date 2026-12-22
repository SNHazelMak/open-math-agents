# S3 x (C5:C8): (120,36)=S3xF20 with the C4 of F20 stretched to C8 (central C2).
StretchHol := function(N, n, k)
  local C, A, a, D, hom;
  C := CyclicGroup(IsPermGroup, N);
  A := AutomorphismGroup(C);
  a := First(AsList(A), x -> Order(x) = k);
  D := CyclicGroup(IsPermGroup, n);
  hom := GroupHomomorphismByImages(D, A, GeneratorsOfGroup(D), [a]);
  return SemidirectProduct(D, hom, C);
end;
CAND := DirectProduct(SymmetricGroup(3), StretchHol(5, 8, 4));

