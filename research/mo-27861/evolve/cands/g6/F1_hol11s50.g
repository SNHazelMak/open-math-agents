# C2 x (C11:C50): (220,7)=C2xHol(C11) with the C10 stretched to C50 (central C5).
StretchHol := function(N, n, k)
  local C, A, a, D, hom;
  C := CyclicGroup(IsPermGroup, N);
  A := AutomorphismGroup(C);
  a := First(AsList(A), x -> Order(x) = k);
  D := CyclicGroup(IsPermGroup, n);
  hom := GroupHomomorphismByImages(D, A, GeneratorsOfGroup(D), [a]);
  return SemidirectProduct(D, hom, C);
end;CAND := DirectProduct(CyclicGroup(IsPermGroup, 2), StretchHol(11, 50, 10));

