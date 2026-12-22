F1_ext := function(m, act, n, abinv)
  local C, Ex, D, c, z, N, hom, E, cE, A, iso, P, I, S, Nm, cls, Bp, B, target;
  Ex := ExtraspecialGroup(32, "-");
  if m = 2 then
    E := Ex; cE := MinimalGeneratingSet(Centre(Ex))[1];
  else
    C := CyclicGroup(m);
    D := DirectProduct(C, Ex);
    c := Image(Embedding(D, 1), MinimalGeneratingSet(C)[1]);
    z := Image(Embedding(D, 2), MinimalGeneratingSet(Centre(Ex))[1]);
    N := Subgroup(D, [c^(m/2) * z]);
    hom := NaturalHomomorphismByNormalSubgroup(D, N);
    E := Image(hom); cE := Image(hom, c);
  fi;
  A := AutomorphismGroup(E);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  I := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  S := SylowSubgroup(P, 5);
  Nm := Normalizer(P, S);
  target := Set(List([0 .. m], i -> cE^(act^i)));
  cls := List(ConjugacyClassesSubgroups(Nm), Representative);
  cls := Filtered(cls, b -> Size(b) = n and Size(Intersection(b, I)) = 1
    and AbelianInvariants(b) = abinv
    and Set(Orbit(b, cE, function(x, p) return Image(PreImagesRepresentative(iso, p), x); end)) = target);
  Bp := cls[1];
  B := Group(List(GeneratorsOfGroup(Bp), x -> PreImagesRepresentative(iso, x)));
  return SemidirectProduct(B, IdentityMapping(B), E);
end;
# Y = Aut(2^{1+4}_-:F20) is the order-640 fixed point (centre C2); K = Y o C4.
F1_yo4 := function()
  local Y, C, W, z, c, N;
  Y := Image(IsomorphismPermGroup(AutomorphismGroup(F1_ext(2, 1, 20, [4]))));
  C := CyclicGroup(IsPermGroup, 4);
  W := DirectProduct(Y, C);
  z := Image(Embedding(W, 1), MinimalGeneratingSet(Centre(Y))[1]);
  c := Image(Embedding(W, 2), MinimalGeneratingSet(C)[1]);
  N := Subgroup(W, [z * c^2]);
  return Image(NaturalHomomorphismByNormalSubgroup(W, N));
end;
CAND := F1_yo4();

