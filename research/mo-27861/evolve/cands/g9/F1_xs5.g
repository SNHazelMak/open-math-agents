# 2^{1+4}_- : S5 with S5 = O^-(4,2) a complement to Inn in Aut(2^{1+4}_-): the maximal member of the X = 2^{1+4}_-:F20 family,
# centre C2 inside G', G/G' = C2, so Hom(C2,C2) again supplies Aut-invariant central automorphisms.
F1_xfull := function(n, abinv)
  local E, A, iso, P, I, cls, Bp, B;
  E := ExtraspecialGroup(32, "-");
  A := AutomorphismGroup(E);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  I := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  cls := List(ConjugacyClassesSubgroups(P), Representative);
  cls := Filtered(cls, b -> Size(b) = n and Size(Intersection(b, I)) = 1 and AbelianInvariants(b) = abinv);
  Bp := cls[1];
  B := Group(List(GeneratorsOfGroup(Bp), x -> PreImagesRepresentative(iso, x)));
  return SemidirectProduct(B, IdentityMapping(B), E);
end;
CAND := F1_xfull(120, [2]);
