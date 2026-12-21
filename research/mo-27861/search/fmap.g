# Twisted Aut map for mo-27861.
# For a complete group H with abelianisation A = C_m and K with no common direct factor,
#   Aut(H x K) = H x F_m(K),   F_m(K) := Omega_m(Z(K)) : Aut(K)   (natural action),
# where Omega_m(Z) = {z in Z(K) : z^m = 1} = Hom(C_m, Z(K)).
# F_m(K) is the subgroup Omega_m(Z(K)) * Aut(K) of the holomorph K : Aut(K).
FMap := function(K, m)
  local A, P, iso, hom, S, Z, Om, gens;
  A := AutomorphismGroup(K);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  hom := GroupHomomorphismByImages(P, A, GeneratorsOfGroup(P),
           List(GeneratorsOfGroup(P), x -> PreImagesRepresentative(iso, x)));
  S := SemidirectProduct(P, hom, K);
  Z := Centre(K);
  Om := Subgroup(K, Filtered(AsList(Z), z -> IsOne(z^m)));
  gens := Concatenation(List(GeneratorsOfGroup(P), x -> Image(Embedding(S, 1), x)),
                        List(GeneratorsOfGroup(Om), x -> Image(Embedding(S, 2), x)));
  if gens = [] then return TrivialGroup(); fi;
  return Subgroup(S, gens);
end;

# Worker: TASKS = [[n, lo, hi], ...], MS = list of m, LIMIT, OUTDIR.
# Line: m n i flag size idn idi zF
#   flag: zl  = K centreless (F_m(K) = Aut K, cannot lie on a cycle)
#         cyc = K cyclic (no cycle of length >= 2 through cyclic groups)
#         same = Omega_m(Z(K)) trivial, so F_m(K) = Aut K (use the ag_ edge)
#         ok / big
# Omega_m(Z) depends only on d = gcd(m, Exponent(Z)), so each d is computed once.
FOneK := function(n, i)
  local K, Z, e, res, cache, m, d, om, s, F, P, z, id;
  K := SmallGroup(n, i);
  Z := Centre(K);
  if IsTrivial(Z) then return List(MS, m -> [m, n, i, "zl", 0, 0, 0, -1]); fi;
  if IsCyclic(K) then return List(MS, m -> [m, n, i, "cyc", 0, 0, 0, -1]); fi;
  e := Exponent(Z);
  cache := rec();
  res := [];
  for m in MS do
    d := Gcd(m, e);
    if d = 1 then
      Add(res, [m, n, i, "same", 0, 0, 0, -1]);
    elif IsBound(cache.(String(d))) then
      Add(res, Concatenation([m], cache.(String(d)){[2 .. 8]}));
    else
      om := Number(AsList(Z), x -> IsOne(x^d));
      s := om * Size(AutomorphismGroup(K));
      if s > LIMIT or not IdGroupsAvailable(s) then
        cache.(String(d)) := [m, n, i, "big", s, 0, 0, -1];
      else
        F := FMap(K, d);
        P := Image(IsomorphismPermGroup(F));
        if IsTrivial(Centre(P)) then z := 0; else z := 1; fi;
        id := IdGroup(P);
        cache.(String(d)) := [m, n, i, "ok", s, id[1], id[2], z];
      fi;
      Add(res, cache.(String(d)));
    fi;
  od;
  return res;
end;

FChunk := function(n, lo, hi)
  local f, k, r, t0;
  f := Concatenation(OUTDIR, "/fm_", String(n), "_", String(lo), ".txt");
  if IsExistingFile(Concatenation(f, ".done")) then return; fi;
  PrintTo(Concatenation(OUTDIR, "/nr_", String(n), ".txt"), NrSmallGroups(n), "\n");
  PrintTo(f, "");
  t0 := Runtime();
  for k in [lo .. Minimum(hi, NrSmallGroups(n))] do
    for r in FOneK(n, k) do
      AppendTo(f, JoinStringsWithSeparator(List(r, String), " "), "\n");
    od;
  od;
  PrintTo(Concatenation(f, ".done"), n, " ", lo, " ", Minimum(hi, NrSmallGroups(n)), " ", Runtime() - t0, "\n");
end;

if IsBound(TASKS) then
  for tt in TASKS do FChunk(tt[1], tt[2], tt[3]); od;
  QuitGap(0);
fi;
