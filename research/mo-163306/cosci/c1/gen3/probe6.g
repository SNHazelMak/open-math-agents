SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Singular vectors of the Jennings square map on the three hyperplanes.
# delta_3 = [P',P] (P')^2. n_i = |{ x Phi : x in G_i, x^2 in delta_3 }|.

Delta3 := function(P)
  local Dp, squares;
  Dp := DerivedSubgroup(P);
  squares := Subgroup(P, List(AsList(Dp), x -> x^2));
  return ClosureGroup(CommutatorSubgroup(Dp, P), squares);
end;;

Singular := function(tag, P, N)
  local Fr, d3, hN, Gs, G, reps, n, x, counts;
  Fr := FrattiniSubgroup(P);
  d3 := Delta3(P);
  if not IsSubgroup(N, Fr) then Print(tag, " Phi not in N\n"); return; fi;
  hN := NaturalHomomorphismByNormalSubgroup(P, N);
  Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
  counts := [];
  for G in Gs do
    reps := RightTransversal(G, Fr);
    n := Number(AsList(reps), x -> x^2 in d3);
    Add(counts, n);
  od;
  Print(tag, " |P/Phi|=", Index(P, Fr), " |Phi/d3|=", Index(Fr, d3),
        " singular=", counts, " equal=", Length(Set(counts))=1, "\n");
end;;

P := SmallGroup(128, 696);
FrP := FrattiniSubgroup(P);
for N in List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel) do
  if IsSubgroup(N, FrP) and Centralizer(P, N) = Centre(N) then
    Singular("SG696", P, N);
    break;
  fi;
od;

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g9_A1.g");
Q := Candidate();
f := GeneratorsOfGroup(Q);
Singular("G9A1", Q, Subgroup(Q, f{[3..10]}));

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r1_yes/cand_equal_involutions_counterexample.g");
data := EqualInvolutionsData();
Singular("EQINV", data[1], data[3]);
QUIT;
