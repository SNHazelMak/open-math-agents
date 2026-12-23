# C3-symmetric quotients of X^3. For an invariant N on which sigma acts
# faithfully, the three overgroups are cycled, so G1~G2~G3. Search for a
# C4-kernel matching that N on cheap invariants.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

Triple := function(X)
  local V, e, sigma;
  V := DirectProduct(X, X, X);
  e := List([1, 2, 3], i -> Embedding(V, i));
  sigma := GroupHomomorphismByImages(V, V,
    Concatenation(List([1, 2, 3], i -> List(GeneratorsOfGroup(X), g -> Image(e[i], g)))),
    Concatenation(List([2, 3, 1], i -> List(GeneratorsOfGroup(X), g -> Image(e[i], g)))));
  if sigma = fail or Order(sigma) <> 3 then return fail; fi;
  return rec(V := V, e := e, sigma := sigma, X := X);
end;

Diag := function(T, H)
  return Subgroup(T.V, List(GeneratorsOfGroup(H),
    h -> Image(T.e[1], h) * Image(T.e[2], h) * Image(T.e[3], h)));
end;

Cheap := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), Length(AbelianInvariants(G)),
          AbelianInvariants(DerivedSubgroup(G)), Size(FrattiniSubgroup(G))];
end;

C4Kernels := function(P)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  if not ForAny(ords, o -> o mod 4 = 0) then return []; fi;
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end));
  res := []; seen := [];
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not t in seen then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c ^ x));
      if hom <> fail then Add(res, PreImage(hab, Kernel(hom))); fi;
    fi;
  od;
  return res;
end;

Index4 := function(P)
  local phi, V, pc, d, mats, res, i, j, k, ker, K;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi); pc := Pcgs(V); d := Length(pc);
  if d > 5 or d < 3 then return rec(d := d, raw := []); fi;
  res := [];
  mats := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  for i in [1..Length(mats)] do
    for j in [i + 1..Length(mats)] do
      if RankMat([mats[i], mats[j]]) < 2 then continue; fi;
      k := Position(mats, mats[i] + mats[j]);
      if k = fail or k < j then continue; fi;
      ker := NullspaceMat(TransposedMat([mats[i], mats[j]]));
      K := Subgroup(V, List(ker, v -> Product([1..d], t -> pc[t] ^ IntFFE(v[t]))));
      Add(res, PreImage(phi, K));
    od;
  od;
  return rec(d := d, raw := res);
end;

TryKernel := function(T, K, id)
  local P, iso, sigma, ab, data, N, cN, Ms, best, m, i, imgs;
  if not IsNormal(T.V, K) then return rec(skip := true, why := "not normal"); fi;
  if Size(T.V) / Size(K) > 2 ^ 14 or Size(T.V) / Size(K) < 2 ^ 13 then
    return rec(skip := true, why := "order", k := LogInt(Size(K), 2));
  fi;
  iso := NaturalHomomorphismByNormalSubgroup(T.V, K);
  P := Image(iso);
  imgs := List(GeneratorsOfGroup(T.V), g -> Image(iso, Image(T.sigma, g)));
  sigma := GroupHomomorphismByImages(P, P,
    List(GeneratorsOfGroup(T.V), g -> Image(iso, g)), imgs);
  if sigma = fail then return rec(skip := true, why := "sigma"); fi;
  ab := AbelianInvariants(P);
  data := Index4(P);
  if data.d > 5 or data.d < 3 then
    return rec(skip := true, why := "d", d := data.d, ab := ab, size := Size(P));
  fi;
  Ms := C4Kernels(P);
  if Ms = [] then
    return rec(skip := true, why := "noC4", ab := ab, size := Size(P), d := data.d);
  fi;
  best := 0;
  for N in data.raw do
    if Image(sigma, N) <> N then continue; fi;
    if AbelianInvariants(P / N) <> [2, 2] then continue; fi;
    cN := Cheap(N);
    for i in [1..Length(Ms)] do
      if Size(ClosureGroup(Ms[i], N)) <> Size(P) then continue; fi;
      m := Number([1..8], t -> Cheap(Ms[i])[t] = cN[t]);
      if m > best then best := m; fi;
    od;
  od;
  return rec(skip := false, id := id, size := Size(P), d := data.d, ab := ab,
             class := NilpotencyClassOfGroup(P), best := best,
             nN := Length(data.raw), nM := Length(Ms));
end;

SearchOne := function(id)
  local X, T, outs, Ks, a, b, H, K, r;
  X := SmallGroup(32, id);
  if IsAbelian(X) or NilpotencyClassOfGroup(X) < 3 then return; fi;
  if Length(AbelianInvariants(X)) <> 2 then return; fi;
  T := Triple(X);
  if T = fail then Print("sigma fail ", id, "\n"); return; fi;
  outs := Filtered(AsList(X), x -> not x in FrattiniSubgroup(X) and Order(x) = 2);
  Ks := [];
  for a in outs do
    K := Diag(T, Subgroup(X, [a]));
    if Size(K) = 2 and IsNormal(T.V, K) then Add(Ks, K); break; fi;
  od;
  for a in outs do
    for b in outs do
      if a >= b then continue; fi;
      if a * b in FrattiniSubgroup(X) then continue; fi;
      H := Subgroup(X, [a, b]);
      if Size(H) <> 4 then continue; fi;
      K := Diag(T, H);
      if Size(K) = 4 and IsNormal(T.V, K) then Add(Ks, K); fi;
      if Length(Ks) >= 3 then break; fi;
    od;
    if Length(Ks) >= 3 then break; fi;
  od;
  Print("id ", id, " kernels ", Length(Ks), " classX ", NilpotencyClassOfGroup(X), "\n");
  for K in Ks do
    r := TryKernel(T, K, id);
    Print("  ", r, "\n");
  od;
end;

Print("start\n");
for id in [1..51] do
  SearchOne(id);
od;
Print("DONE\n");
QUIT;
