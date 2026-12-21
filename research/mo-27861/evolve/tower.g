# Tower evaluator for mo-27861.  Expects CAND (a group), TOUT (output path), DEPTH, CAP.
# Writes one line per tower level:
#   L k size zsize dsize exp nilp abinv zabinv nrcc idn idi
# plus "ISO j k true|false" for invariant-equal pairs and a final "END reason ...".
# A first isomorphic pair (j,k) with k-j >= 2 is a SOLVE (minimal period k-j).
TInv := function(G)
  local Z, D, id;
  Z := Centre(G); D := DerivedSubgroup(G);
  if Size(G) <= 2000 and IdGroupsAvailable(Size(G)) then id := IdGroup(G); else id := [0, 0]; fi;
  return [Size(G), Size(Z), Size(D), Exponent(G), IsNilpotentGroup(G),
          AbelianInvariants(G), AbelianInvariants(Z), NrConjugacyClasses(G), id[1], id[2]];
end;

TSame := function(a, b) return a{[1..8]} = b{[1..8]}; end;

# Twisted map for G = H x K with H complete, H/H' = A (abelian invariants FA):
#   Aut(H x K) = H x FAMap(K),  FAMap(K) = Hom(A, Z(K)) : Aut(K)  (diagonal action).
# Built inside the holomorph K^r : Aut(K), r = Length(FA).
FAMap := function(K, inv)
  local r, D, emb, gensD, AK, iso, P, hom, S, gens, i, Z, Om;
  r := Length(inv);
  D := CallFuncList(DirectProduct, List([1 .. r], i -> K));
  emb := List([1 .. r], i -> Embedding(D, i));
  gensD := Concatenation(List(emb, e -> List(GeneratorsOfGroup(K), x -> Image(e, x))));
  AK := AutomorphismGroup(K);
  iso := IsomorphismPermGroup(AK);
  P := Image(iso);
  hom := GroupHomomorphismByImages(P, AutomorphismGroup(D), GeneratorsOfGroup(P),
    List(GeneratorsOfGroup(P), function(p)
      local a;
      a := PreImagesRepresentative(iso, p);
      return GroupHomomorphismByImages(D, D, gensD,
        Concatenation(List(emb, e -> List(GeneratorsOfGroup(K), x -> Image(e, Image(a, x))))));
    end));
  S := SemidirectProduct(P, hom, D);
  gens := List(GeneratorsOfGroup(P), x -> Image(Embedding(S, 1), x));
  Z := Centre(K);
  for i in [1 .. r] do
    Om := Filtered(AsList(Z), z -> IsOne(z^inv[i]));
    Append(gens, List(Om, z -> Image(Embedding(S, 2), Image(emb[i], z))));
  od;
  if gens = [] then return TrivialGroup(IsPermGroup); fi;
  return Subgroup(S, gens);
end;

TStep := function(K)
  if IsBound(FA) then return FAMap(K, FA); fi;
  return AutomorphismGroup(K);
end;

TPr := function(k, v)
  AppendTo(TOUT, "L ", k, " ", v[1], " ", v[2], " ", v[3], " ", v[4], " ", v[5], " ",
    ReplacedString(String(v[6]), " ", ""), " ", ReplacedString(String(v[7]), " ", ""), " ",
    v[8], " ", v[9], " ", v[10], "\n");
end;

TRun := function()
  local tw, inv, k, A, j, iso;
  PrintTo(TOUT, "");
  tw := [Image(IsomorphismPermGroup(CAND))];
  inv := [TInv(tw[1])];
  TPr(0, inv[1]);
  for k in [1 .. DEPTH] do
    A := TStep(tw[k]);
    if Size(A) > CAP then AppendTo(TOUT, "END cap ", Size(A), "\n"); return; fi;
    A := Image(IsomorphismPermGroup(A));
    A := Image(SmallerDegreePermutationRepresentation(A));
    Add(tw, A); Add(inv, TInv(A)); TPr(k, inv[k + 1]);
    for j in [1 .. k] do
      if TSame(inv[j], inv[k + 1]) then
        iso := IsomorphismGroups(tw[j], A) <> fail;
        AppendTo(TOUT, "ISO ", j - 1, " ", k, " ", iso, "\n");
        if iso then AppendTo(TOUT, "END period ", j - 1, " ", k, "\n"); return; fi;
      fi;
    od;
    if IsTrivial(Centre(A)) then AppendTo(TOUT, "END centreless ", k, "\n"); return; fi;
  od;
  AppendTo(TOUT, "END depth\n");
end;
TRun();
QUIT;
