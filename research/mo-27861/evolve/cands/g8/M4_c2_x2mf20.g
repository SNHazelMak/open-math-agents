M4_xsp := function(sign, n, pred)
  local N, A, I, P, iso, cls, Bp, B;
  N := ExtraspecialGroup(32, sign);
  A := AutomorphismGroup(N);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  I := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  cls := List(Filtered(ConjugacyClassesSubgroups(P),
    c -> Size(Representative(c)) = n), Representative);
  cls := Filtered(cls, b -> Size(Intersection(b, I)) = 1 and pred(b));
  Bp := cls[1];
  B := Group(List(GeneratorsOfGroup(Bp),
    x -> PreImagesRepresentative(iso, x)));
  return SemidirectProduct(B, IdentityMapping(B), N);
end;
CAND := DirectProduct(CyclicGroup(IsPermGroup, 2),
  M4_xsp("-", 20, b -> AbelianInvariants(b) = [4]));
