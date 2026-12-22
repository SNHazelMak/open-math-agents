# Library for claim C1 (twisted-cycle reduction), mo-27861 / aletheia / g10.
#
# For a finite group K and a finite abelian group T given by a list inv of
# (prime-power) cyclic orders, T = C_inv[1] x ... x C_inv[r],
#   F_T(K) := Hom(T, Z(K)) : Aut(K),   Hom(T, Z(K)) = Omega_inv[1](Z) x ... x Omega_inv[r](Z),
# with Aut(K) acting diagonally by restriction to Z(K).  Built inside Z(K)^r : Aut(K).

TwAutData := function(K)
  local AK, iso;
  AK := AutomorphismGroup(K);
  iso := IsomorphismPermGroup(AK);
  return rec(K := K, Z := Centre(K), iso := iso, P := Image(iso));
end;

TwOmegaGens := function(Z, m)
  return GeneratorsOfGroup(Subgroup(Z, Filtered(AsList(Z), z -> IsOne(z^m))));
end;

TwFMap := function(dat, inv)
  local K, Z, P, iso, r, D, emb, gZ, gD, auts, A, hom, S, gens, i;
  K := dat.K; Z := dat.Z; P := dat.P; iso := dat.iso;
  r := Length(inv);
  if r = 0 then return P; fi;
  D := DirectProduct(List([1 .. r], i -> Z));
  emb := List([1 .. r], i -> Embedding(D, i));
  gZ := GeneratorsOfGroup(Z);
  gD := Concatenation(List(emb, e -> List(gZ, z -> Image(e, z))));
  if IsTrivial(P) then
    return Subgroup(D, Concatenation(List([1 .. r], i -> List(TwOmegaGens(Z, inv[i]), z -> Image(emb[i], z)))));
  fi;
  auts := List(GeneratorsOfGroup(P), function(p)
    local a;
    a := PreImagesRepresentative(iso, p);
    return GroupHomomorphismByImagesNC(D, D, gD,
      Concatenation(List(emb, e -> List(gZ, z -> Image(e, Image(a, z))))));
  end);
  A := Group(auts, IdentityMapping(D));
  hom := GroupHomomorphismByImagesNC(P, A, GeneratorsOfGroup(P), auts);
  S := SemidirectProduct(P, hom, D);
  gens := List(GeneratorsOfGroup(P), x -> Image(Embedding(S, 1), x));
  for i in [1 .. r] do
    Append(gens, List(TwOmegaGens(Z, inv[i]), z -> Image(Embedding(S, 2), Image(emb[i], z))));
  od;
  return Subgroup(S, gens);
end;

# All twist classes T (mod exp Z) as sorted prime-power lists with |Hom(T, Z)| <= bound.
# (T tensor Z/e is determined by such a list; distinct lists = non-isomorphic T/eT.)
TwClasses := function(Z, bound)
  local e, types, res, rec_, p, a;
  e := Exponent(Z);
  types := [];
  for p in Set(Factors(e)) do
    for a in [1 .. Number(Factors(e), q -> q = p)] do
      Add(types, [p^a, Number(AsList(Z), z -> IsOne(z^(p^a)))]);
    od;
  od;
  res := [];
  rec_ := function(k, cur, w)
    local c, t;
    if k > Length(types) then Add(res, [ShallowCopy(cur), w]); return; fi;
    t := types[k];
    c := 0;
    while w * t[2]^c <= bound do
      rec_(k + 1, Concatenation(cur, ListWithIdenticalEntries(c, t[1])), w * t[2]^c);
      c := c + 1;
    od;
  end;
  if e = 1 then return [[[], 1]]; fi;
  rec_(1, [], 1);
  return res;
end;

TwSmall := function(G)
  local P;
  P := Image(IsomorphismPermGroup(G));
  return Image(SmallerDegreePermutationRepresentation(P));
end;

# Rigorous lower bound |Aut L| >= |Inn L| * |Hom(L/L'Z(L), Z(L))| / |Z_2(L)/Z(L)|
# (central automorphisms x -> x f(x), f in Hom(L/L'Z(L), Z(L)), together with Inn L; their intersection is Z_2/Z).
TwAutLB := function(L, ZL)
  local a, b, nat;
  a := AbelianInvariants(Image(NaturalHomomorphismByNormalSubgroup(L, ClosureGroup(DerivedSubgroup(L), ZL))));
  b := AbelianInvariants(ZL);
  nat := NaturalHomomorphismByNormalSubgroup(L, ZL);
  return Size(Image(nat)) * Product(List(a, x -> Product(List(b, y -> Gcd(x, y))))) / Size(Centre(Image(nat)));
end;
