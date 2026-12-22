M3_xsp := function(sign, n, pred)
  local N, A, I, P, iso, cls, B, Bp;
  N := ExtraspecialGroup(32, sign);
  A := AutomorphismGroup(N);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  I := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  cls := List(Filtered(ConjugacyClassesSubgroups(P),
    c -> Size(Representative(c)) = n), Representative);
  cls := Filtered(cls,
    b -> Size(Intersection(b, I)) = 1 and pred(b));
  Bp := cls[1];
  B := Group(List(GeneratorsOfGroup(Bp),
    x -> PreImagesRepresentative(iso, x)));
  return SemidirectProduct(B, IdentityMapping(B), N);
end;
CAND := M3_xsp("-", 20, b -> AbelianInvariants(b) = [4]);
