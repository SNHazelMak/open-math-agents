D := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/";
OUT := Concatenation(D, "tsearch.log");
PrintTo(OUT, "");
P := function(G) local A; A:=Image(IsomorphismPermGroup(G)); return Image(SmallerDegreePermutationRepresentation(A)); end;
# T_n(K) = Omega_n(Z(K))^m semidirect Aut(K)
T := function(K, n, m)
  local A, Z, Om, gens, ag, aut, hom, Omm, embs, imgs, a, i;
  A := AutomorphismGroup(K);
  if Size(A) > CAPT then return fail; fi;
  Z := Centre(K);
  Om := Subgroup(Z, Filtered(Elements(Z), z -> IsOne(z^n)));
  if Size(Om) = 1 then return P(A); fi;
  Omm := DirectProduct(List([1..m], i -> Om));
  embs := List([1..m], i -> Embedding(Omm, i));
  ag := GeneratorsOfGroup(A);
  imgs := [];
  for a in ag do
    Add(imgs, GroupHomomorphismByImages(Omm, Omm,
      Concatenation(List([1..m], i -> List(GeneratorsOfGroup(Om), x -> Image(embs[i], x)))),
      Concatenation(List([1..m], i -> List(GeneratorsOfGroup(Om), x -> Image(embs[i], x^a))))));
  od;
  hom := GroupHomomorphismByImages(A, Group(imgs), ag, imgs);
  return P(SemidirectProduct(A, hom, Omm));
end;
Inv := function(G) return [Size(G), Size(Centre(G)), Size(DerivedSubgroup(G)), AbelianInvariants(G), AbelianInvariants(Centre(G)), NrConjugacyClasses(G)]; end;
CAPT := 20000;
Run := function(K0, n, m, tag)
  local tw, inv, k, X, j, iso;
  tw := [P(K0)]; inv := [Inv(tw[1])];
  for k in [1..6] do
    X := T(tw[k], n, m);
    if X = fail or Size(X) > CAPT then return; fi;
    if IsTrivial(Centre(X)) then return; fi;
    Add(tw, X); Add(inv, Inv(X));
    for j in [1..k] do
      if inv[j] = inv[k+1] then
        iso := IsomorphismGroups(tw[j], X) <> fail;
        if iso then
          if k+1-j >= 2 then AppendTo(OUT, "CYCLE ", tag, " n=", n, " m=", m, " ", j-1, "->", k, " ", List(tw, Size), "\n"); fi;
          if k+1-j = 1 and j = 1 then AppendTo(OUT, "FIX ", tag, " n=", n, " m=", m, " ", Size(X), "\n"); fi;
          return;
        else AppendTo(OUT, "NEAR ", tag, " n=", n, " m=", m, " ", j-1, "->", k, " ", List(tw, Size), "\n");
        fi;
      fi;
    od;
  od;
end;
for N in [2..100] do
  for i in [1..NrSmallGroups(N)] do
    K := SmallGroup(N, i);
    if not IsTrivial(Centre(K)) and not IsCyclic(K) then
      for nm in [[2,1],[4,1],[6,1],[2,2],[3,1]] do
        Run(K, nm[1], nm[2], Concatenation(String(N), ",", String(i)));
      od;
    fi;
  od;
  AppendTo(OUT, "done ", N, "\n");
od;
QUIT;
