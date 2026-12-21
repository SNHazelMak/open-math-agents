# Analyse M ~= N cases at small order: which overgroup of N is the odd one, and what separates it.
# Output: one line per (P, N, M) case with features, then a summary.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");
Read(Concatenation(DIR, "/search.g"));

AnInv := function(G)
  return [AbelianInvariants(G), Size(Centre(G)), Exponent(G),
          Number(G, x -> Order(x) <= 2), NilpotencyClassOfGroup(G),
          AbelianInvariants(Centre(G)), Size(DerivedSubgroup(G))];
end;
AnNames := ["ab", "Z", "exp", "inv", "class", "Zab", "|G'|"];

AnGroup := function(n, i, out)
  local P, d, phi, V, pc, funcs, maxsub, f, kerbasis, K, j1, j2, j3, Ms, M, N, idN, Gs, ids, odd, KM, feat,
        invs, sep, cnt, triples, t, oddContainsM, nInv, identity;
  P := SmallGroup(2^n, i);
  d := Length(AbelianInvariants(P));
  if d < 2 then return 0; fi;
  Ms := MOKernelsToC4(P);
  if Length(Ms) = 0 then return 0; fi;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi); pc := Pcgs(V);
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  maxsub := [];
  for f in funcs do
    kerbasis := NullspaceMat(TransposedMat([f]));
    Add(maxsub, PreImage(phi, Subgroup(V, List(kerbasis, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))))));
  od;
  cnt := 0;
  for j1 in [1..Length(funcs)] do for j2 in [j1+1..Length(funcs)] do
    j3 := Position(funcs, funcs[j1] + funcs[j2]);
    if j3 < j2 then continue; fi;
    Gs := [maxsub[j1], maxsub[j2], maxsub[j3]];
    N := Intersection(Gs[1], Gs[2]);
    idN := IdGroup(N);
    for M in Ms do
      if IdGroup(M) <> idN then continue; fi;
      ids := List(Gs, IdGroup);
      if ids[1] = ids[2] and ids[2] = ids[3] then
        AppendTo(out, "HIT ", n, " ", i, "\n"); continue;
      fi;
      if ids[1] = ids[2] then odd := 3; elif ids[1] = ids[3] then odd := 2; elif ids[2] = ids[3] then odd := 1;
      else odd := 0; fi;
      KM := ClosureGroup(M, List(GeneratorsOfGroup(P), g -> g^2));
      invs := List(Gs, AnInv);
      if odd > 0 then
        sep := Filtered([1..Length(AnNames)], k -> invs[odd][k] <> invs[(odd mod 3) + 1][k]);
        identity := Concatenation("odd=", String(odd), " oddIsKM=", String(Gs[odd] = KM),
          " KMisAG=", String(KM in Gs), " oddContainsM=", String(IsSubset(Gs[odd], M)),
          " MinN=", String(IsSubset(N, M)), " |M/MnN|=", String(Size(M) / Size(Intersection(M, N))),
          " sep=", String(AnNames{sep}),
          " invOdd=", String(invs[odd][4]), " invPair=", String(invs[(odd mod 3) + 1][4]),
          " invP=", String(Number(P, x -> Order(x) <= 2)), " invN=", String(Number(N, x -> Order(x) <= 2)));
      else
        identity := "odd=none(all distinct)";
      fi;
      AppendTo(out, "CASE ", n, " ", i, " ", identity, "\n");
      cnt := cnt + 1;
    od;
  od; od;
  return cnt;
end;

for n in [3..7] do
  for i in [1..NumberSmallGroups(2^n)] do AnGroup(n, i, OUT); od;
od;
QUIT;
