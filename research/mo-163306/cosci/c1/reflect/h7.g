# H7 partial realisation: P <= S with the three overgroups of N pairwise S-conjugate, g with G1^g = G2 not normalising P,
# and a C4-kernel M of P with MN = P. Run in mo-163306.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
stats := rec(P:=0, marks:=0, conjG:=0, conjGnonnorm:=0, withM:=0, MconjN:=0, MisoN:=0, ex:=[]);;
TestP := function(S, P)
  local tt, tr, G, Ms, g, ok, M;
  if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), a -> a mod 4 = 0) then return; fi;
  stats.P := stats.P + 1;
  tt := EvTriples(P); Ms := EvKernelsToC4(P);
  for tr in tt[2] do
    stats.marks := stats.marks + 1;
    G := tt[1]{tr[2]};
    if not (IsConjugate(S, G[1], G[2]) and IsConjugate(S, G[1], G[3])) then continue; fi;
    stats.conjG := stats.conjG + 1;
    g := RepresentativeAction(S, G[1], G[2]);
    ok := not (P^g = P) or ForAny(RightTransversal(Normalizer(S, G[1]), Intersection(Normalizer(S, G[1]), Normalizer(S, P))), c -> P^(c*g) <> P);
    if not ok then continue; fi;
    stats.conjGnonnorm := stats.conjGnonnorm + 1;
    M := Filtered(Ms, m -> Size(ClosureGroup(m, tr[1])) = Size(P));
    if M = [] then continue; fi;
    stats.withM := stats.withM + 1;
    if ForAny(M, m -> IsConjugate(S, m, tr[1])) then stats.MconjN := stats.MconjN + 1; fi;
    if ForAny(M, m -> Size(P) <= 512 and EvInv(m) = EvInv(tr[1]) and EvIso(m, tr[1])) then
      stats.MisoN := stats.MisoN + 1; Add(stats.ex, [Size(S), Size(P), IdGroup(tr[1])]);
    fi;
  od;
end;;
S := SylowSubgroup(SymmetricGroup(8), 2);;
for c in ConjugacyClassesSubgroups(S) do TestP(S, Representative(c)); od;
Print("Sym8 Sylow ", stats, "\n");
S := SylowSubgroup(GL(4, 2), 2);;
S := Image(IsomorphismPermGroup(S));;
for c in ConjugacyClassesSubgroups(S) do TestP(S, Representative(c)); od;
Print("+GL(4,2) Sylow ", stats, "\n");
S := SylowSubgroup(SymmetricGroup(16), 2);;
start := Runtime();;
while Runtime() - start < 300000 do
  P := Group(List([1..3 + Random([0, 1])], i -> Random(S)));
  if Size(P) >= 2^7 and Size(P) <= 2^11 then TestP(S, P); fi;
od;
Print("+Sym16 Sylow random ", stats, "\n");
QUIT;
