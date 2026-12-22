X2Extension := function(N, q)
  local A, S, a, B, G;
  A := AutomorphismGroup(N);
  S := SylowSubgroup(A, q);
  for a in Elements(S) do
    if Order(a) = q then
      B := Subgroup(A, [a]);
      G := SemidirectProduct(B, N);
      if Size(Centre(G)) = Size(Centre(N)) then return G; fi;
    fi;
  od;
  Error("no fixed-free coprime automorphism");
end;
X2CentralProduct := function(G, m)
  local D, e1, e2, z, c, p;
  D := DirectProduct(G, CyclicGroup(m));
  e1 := Embedding(D, 1);
  e2 := Embedding(D, 2);
  p := Size(Centre(G));
  z := Image(e1, MinimalGeneratingSet(Centre(G))[1]);
  c := Image(e2, MinimalGeneratingSet(Source(e2))[1])^(m / p);
  return Image(NaturalHomomorphismByNormalSubgroup(D, Subgroup(D, [z*c])));
end;
CAND := X2CentralProduct(X2Extension(SmallGroup(125, 3), 3), 25);
