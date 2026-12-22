# Same K under F_5: Hom(C5, Z(K)) = C5 feeds back into the stretched centre.
FA := [5];
StretchHol := function(N, n, k)
  local C, A, a, D, hom;
  C := CyclicGroup(IsPermGroup, N);
  A := AutomorphismGroup(C);
  a := First(AsList(A), x -> Order(x) = k);
  D := CyclicGroup(IsPermGroup, n);
  hom := GroupHomomorphismByImages(D, A, GeneratorsOfGroup(D), [a]);
  return SemidirectProduct(D, hom, C);
end;CAND := DirectProduct(CyclicGroup(IsPermGroup, 2), StretchHol(11, 50, 10));

