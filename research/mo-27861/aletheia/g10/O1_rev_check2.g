# O1_rev_check2.g  (GAP 4.16.1)
# Lemma check along arbitrary automorphism towers (no cycle assumed).  For every step
# G -> A = Aut G we verify the three monotonicity facts used in the proof:
#   (F) |G/F(G)| divides |A/F(A)|            (G/F(G) ~ normal subgroup Inn(G)F(A)/F(A))
#   (R) |G/R(G)| divides |A/R(A)|
#   (S) |G^oo| / |G^oo cap Z(G)| divides |A^oo|   (I^oo <= A^oo)
#   (E) if |A/F(A)| = |G/F(G)| then Out(G) = A/Inn(G) is nilpotent
#       and Inn(G) * F(A) = A.
# Towers start at every SmallGroup of order 2..ORDMAX, depth DEPTH, |Aut| cap CAP.
OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O1_rev_check2.out";
ORDMAX := 40; DEPTH := 4; CAP := 50000;
PrintTo(OUT, "GAP ", GAPInfo.Version, " ORDMAX=", ORDMAX, " DEPTH=", DEPTH, " CAP=", CAP, "\n");
steps := 0; bad := 0; eqsteps := 0; strict := 0;

Step := function(G)
  local A, iso, P, Inn, fG, fA, rG, rA, sG, sA, ok;
  A := AutomorphismGroup(G);
  if Size(A) > CAP then return fail; fi;
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  Inn := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  fG := Index(G, FittingSubgroup(G)); fA := Index(P, FittingSubgroup(P));
  rG := Index(G, RadicalGroup(G));    rA := Index(P, RadicalGroup(P));
  sG := Size(PerfectResiduum(G)) / Size(Intersection(PerfectResiduum(G), Centre(G)));
  sA := Size(PerfectResiduum(P));
  ok := fA mod fG = 0 and rA mod rG = 0 and sA mod sG = 0;
  steps := steps + 1;
  if fA = fG then
    eqsteps := eqsteps + 1;
    if not (IsNilpotentGroup(FactorGroup(P, Inn)) and
            Size(ClosureGroup(Inn, FittingSubgroup(P))) = Size(P)) then ok := false; fi;
  else
    strict := strict + 1;
  fi;
  if not ok then bad := bad + 1; AppendTo(OUT, "VIOLATION at group of order ", Size(G), " ", [fG, fA, rG, rA, sG, sA], "\n"); fi;
  return Image(SmallerDegreePermutationRepresentation(P));
end;

for n in [2 .. ORDMAX] do
  for i in [1 .. NrSmallGroups(n)] do
    G := Image(IsomorphismPermGroup(SmallGroup(n, i)));
    for d in [1 .. DEPTH] do
      if IsTrivial(G) then break; fi;
      G := Step(G);
      if G = fail then break; fi;
    od;
  od;
od;
AppendTo(OUT, "steps=", steps, " violations=", bad, " equality steps=", eqsteps,
  " strict-increase steps=", strict, "\nDONE\n");
QUIT;
