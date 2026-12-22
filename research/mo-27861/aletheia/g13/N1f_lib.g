# N1f library: shear subgroup S = Hom(Q,C) inside the relative automorphism group R of a cover P -> Q = P/N.
# Used by N1f_check2.g. (N1f_screen.g contains a verbatim copy so that it is self-contained.)

N1fHomCount := function(Q, C)
  # |Hom(Q,C)| for C abelian, computed from abelian invariants only
  local a, b, x, y, t;
  a := AbelianInvariants(Q); b := AbelianInvariants(C); t := 1;
  for x in a do for y in b do t := t * Gcd(x, y); od; od;
  return t;
end;

# Returns a record with all quantities, and a list of violated assertions in .bad
N1fCover := function(P, N, A)
  local p, hom, Q, gensP, stab, act, R, C, homs, shears, u, s, S, IN, M, Zn, d, r,
        bad, SI, g, b, lam, cnt, x;
  bad := [];
  p := PrimePGroup(P);
  hom := NaturalHomomorphismByNormalSubgroup(P, N);
  Q := Image(hom);
  gensP := GeneratorsOfGroup(P);
  stab := Stabilizer(A, N, function(U, a) return Image(a, U); end);
  act := ActionHomomorphism(stab, AsList(Q),
           function(q, a) return Image(hom, Image(a, PreImagesRepresentative(hom, q))); end);
  R := Kernel(act);
  lam := Size(Image(act));
  C := Intersection(Centre(P), N);
  homs := AllHomomorphisms(Q, C);
  if Length(homs) <> N1fHomCount(Q, C) then Add(bad, "homcount"); fi;
  shears := [];
  for u in homs do
    s := GroupHomomorphismByImages(P, P, gensP, List(gensP, g -> g * Image(u, Image(hom, g))));
    if s = fail or not IsBijective(s) then Add(bad, "shear not automorphism"); return rec(bad := bad); fi;
    if not s in R then Add(bad, "shear not in R"); fi;
    Add(shears, s);
  od;
  S := Subgroup(A, shears);
  if Size(S) <> Length(homs) then Add(bad, "shear map not injective/closed"); fi;
  if not IsAbelian(S) then Add(bad, "S nonabelian"); fi;
  # S centralises Inn(P)
  for s in GeneratorsOfGroup(S) do
    for g in gensP do
      if s * ConjugatorAutomorphism(P, g) <> ConjugatorAutomorphism(P, g) * s then
        Add(bad, "S does not centralise Inn P");
      fi;
    od;
  od;
  # S normal in R
  for b in GeneratorsOfGroup(R) do
    for s in GeneratorsOfGroup(S) do
      if not s^b in S then Add(bad, "S not normal in R"); fi;
    od;
  od;
  IN := Subgroup(A, Concatenation([IdentityMapping(P)],
          List(GeneratorsOfGroup(N), x -> ConjugatorAutomorphism(P, x))));
  if Size(IN) <> Index(N, C) then Add(bad, "|I_N| <> |N:C|"); fi;
  if not IsSubgroup(R, IN) then Add(bad, "I_N not in R"); fi;
  Zn := Centre(N);
  M := Subgroup(N, Filtered(AsList(Zn), x -> ForAll(gensP, g -> Comm(g, x) in C)));
  SI := ClosureGroup(S, IN);
  if Size(SI) <> Size(S) * Index(N, M) then Add(bad, "|S I_N| <> |S||N:M|"); fi;
  if Size(R) mod Size(SI) <> 0 then Add(bad, "|S I_N| does not divide |R|"); fi;
  d := Length(AbelianInvariants(Q / FrattiniSubgroup(Q)));
  if IsTrivial(C) then r := 0; else r := Length(AbelianInvariants(Omega(C, p, 1))); fi;
  if Length(homs) < p^(d * r) then Add(bad, "|Hom(Q,C)| < p^(dr)"); fi;
  # if R = S then R is abelian and centralises Inn(P): successor kernel is central
  if Size(R) = Size(S) then
    if not IsAbelian(R) then Add(bad, "R=S but R nonabelian"); fi;
  fi;
  return rec(bad := bad, p := p, nP := Size(P), nN := Size(N), nC := Size(C), nR := Size(R),
             nS := Size(S), nNM := Index(N, M), lam := lam, d := d, r := r,
             central := IsSubset(Centre(P), N), Qab := IsAbelian(Q));
end;
