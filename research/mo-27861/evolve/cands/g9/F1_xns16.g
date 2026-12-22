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
# X = 2^{1+4}_-:F20; H = <E, C5, t*s> in X x C_q (t of order 4 in F20, s of order q); K = H/<z*s^(q/2)>.
F1_ns := function(q)
  local X, ip, Xp, Cq, W, e1, s, Bx, bt, b5, Eg, z, H, N;
  X := F1_ext(2, 1, 20, [4]);
  Bx := Image(Embedding(X, 1));
  bt := First(AsList(Bx), x -> Order(x) = 4);
  b5 := First(AsList(Bx), x -> Order(x) = 5);
  Eg := Image(Embedding(X, 2));
  z := MinimalGeneratingSet(Centre(Eg))[1];
  ip := IsomorphismPermGroup(X);
  Xp := Image(ip);
  Cq := CyclicGroup(IsPermGroup, q);
  W := DirectProduct(Xp, Cq);
  e1 := Embedding(W, 1);
  s := Image(Embedding(W, 2), MinimalGeneratingSet(Cq)[1]);
  H := Subgroup(W, Concatenation(List(GeneratorsOfGroup(Eg), g -> Image(e1, Image(ip, g))),
         [Image(e1, Image(ip, b5)), Image(e1, Image(ip, bt)) * s]));
  N := Subgroup(H, [Image(e1, Image(ip, z)) * s^(q/2)]);
  return Image(NaturalHomomorphismByNormalSubgroup(H, N));
end;
CAND := F1_ns(16);


