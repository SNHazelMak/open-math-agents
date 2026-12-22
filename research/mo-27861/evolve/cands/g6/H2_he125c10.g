# 5^{1+2}:(C5 x <-1>) with a unipotent symplectic C5, order 1250, Z = C5; G/G' has a C5 so Hom(G,Z) gives central automorphisms that may keep Z(Aut) nontrivial.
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
CAND := H2_heis(5, "c10");

