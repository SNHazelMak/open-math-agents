# Q8:C243 (order 1944, Z = C162) twisted by A = C2
F1Q8 := SmallGroup(8, 4);
F1C := CyclicGroup(243);
F1hom := GroupHomomorphismByImages(F1C, AutomorphismGroup(F1Q8), [MinimalGeneratingSet(F1C)[1]], [First(AsList(AutomorphismGroup(F1Q8)), a -> Order(a) = 3)]);
FA := [2];
CAND := SemidirectProduct(F1C, F1hom, F1Q8);
