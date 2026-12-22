# C2 x (C9:C54): (108,26)=C2x(C9:C6) with the C6 stretched to C54 (central C9).
StretchHol := function(N, n, k)
  local C, A, a, D, hom;
  C := CyclicGroup(IsPermGroup, N);
  A := AutomorphismGroup(C);
  a := First(AsList(A), x -> Order(x) = k);
  D := CyclicGroup(IsPermGroup, n);
  hom := GroupHomomorphismByImages(D, A, GeneratorsOfGroup(D), [a]);
  return SemidirectProduct(D, hom, C);
end;CAND := DirectProduct(CyclicGroup(IsPermGroup, 2), StretchHol(9, 54, 6));

