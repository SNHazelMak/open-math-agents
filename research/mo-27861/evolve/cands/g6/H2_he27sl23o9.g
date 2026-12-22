# (3^{1+2}:SL(2,3)) o C9, central product over Z = C3, order 1944, Z = C9: the He27:SL(2,3) tower (648->1296->864) with a larger centre.
H2_heis := function(p, which)
  local N, A, iso, P, D, O, K, B, S, Q;
  N := Image(IsomorphismPcGroup(SmallGroup(p^3, 3)));
  A := AutomorphismGroup(N);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  D := DerivedSubgroup(P);
  O := PCore(D, p);
  K := ComplementClassesRepresentatives(D, O)[1];
  if which = "sl23" or which = "bs4" then
    S := SylowSubgroup(K, 2);
    if Size(S) = 8 then Q := S; else Q := First(MaximalSubgroups(S), x -> IdGroup(x) = [8, 4]); fi;
    B := Normalizer(K, Q);
    if which = "sl23" and Size(B) > 24 then B := DerivedSubgroup(B); fi;
  elif which = "dic3" then
    B := Normalizer(K, SylowSubgroup(K, 3));
  elif which = "c10" then
    B := ClosureGroup(SylowSubgroup(K, p), Centre(K));
  elif which = "borel" then
    B := Normalizer(K, SylowSubgroup(K, p));
  fi;
  B := Group(List(GeneratorsOfGroup(B), b -> PreImagesRepresentative(iso, b)));
  return SemidirectProduct(B, N);
end;
H2_o9 := function()
  local G, D, e1, e2, z, c, C;
  C := CyclicGroup(9);
  G := Image(IsomorphismPcGroup(H2_heis(3, "sl23")));
  D := DirectProduct(G, C);
  e1 := Embedding(D, 1); e2 := Embedding(D, 2);
  z := Image(e1, MinimalGeneratingSet(Centre(G))[1]);
  c := Image(e2, MinimalGeneratingSet(C)[1])^3;
  return Image(NaturalHomomorphismByNormalSubgroup(D, Subgroup(D, [z*c])));
end;
CAND := H2_o9();

