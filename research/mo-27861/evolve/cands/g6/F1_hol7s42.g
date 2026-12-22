# C2 x (C7:C42): (84,7)=C2xHol(C7) with the C6 stretched to C42 (central C7), p=7 analogue of the 1100 -> 1100 step.
StretchHol := function(N, n, k)
  local C, A, a, D, hom;
  C := CyclicGroup(IsPermGroup, N);
  A := AutomorphismGroup(C);
  a := First(AsList(A), x -> Order(x) = k);
  D := CyclicGroup(IsPermGroup, n);
  hom := GroupHomomorphismByImages(D, A, GeneratorsOfGroup(D), [a]);
  return SemidirectProduct(D, hom, C);
end;
CAND := DirectProduct(CyclicGroup(IsPermGroup, 2), StretchHol(7, 42, 6));

