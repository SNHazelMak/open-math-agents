# Diagnose O4Plane Omega and the two triples (overgroups of N vs intermediates of M).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");
SizeScreen([4000, 24]);;
P := O4Plane([1,13,6,0,0,17,24,49,5,16,0,36], [0,0,0,0,0,0,0,0,0,0,0,3,0]);
Print("order ", Size(P), " class ", NilpotencyClassOfGroup(P), " ab ", AbelianInvariants(P), "\n");
g := Pcgs(P);
# O4Mark: M omits gens 1 and 7; N omits gens 4 and 5.
M := Subgroup(P, g{Difference([1..Length(g)], [1, 7])});
N := Subgroup(P, g{Difference([1..Length(g)], [4, 5])});
Print("marked |M| ", Size(M), " |N| ", Size(N), " |MnN| ", Size(Intersection(M, N)), "\n");
Print("P/M ", AbelianInvariants(P/M), " P/N ", AbelianInvariants(P/N), "\n");
Print("OmM ", Size(Omega(M, 2, 1)), " OmN ", Size(Omega(N, 2, 1)), "\n");
Print("expM ", Exponent(M), " expN ", Exponent(N), "\n");
Print("abM ", AbelianInvariants(M), " abN ", AbelianInvariants(N), "\n");
# involution counts (not the generated subgroup)
im := Number(M, x -> Order(x) <= 2);
invo := Number(N, x -> Order(x) <= 2);
Print("invCount M ", im, " N ", invo, "\n");
# where do involutions of M live relative to D = M meet N
D := Intersection(M, N);
Print("|D| ", Size(D), " OmD ", Size(Omega(D, 2, 1)), " invD ", Number(D, x -> Order(x) <= 2), "\n");
# intermediates between D and M: subgroups of order 2|D| inside M containing D
# M/D should be C2^2 if this is the marked plane
Print("M/D ", AbelianInvariants(M/D), " N/D ", AbelianInvariants(N/D), "\n");
h := NaturalHomomorphismByNormalSubgroup(M, D);
Q := Image(h);
subs := MaximalSubgroups(Q);
Print("intermediates ", Length(subs), "\n");
ids := [];
for s in subs do
  S := PreImage(h, s);
  Add(ids, [Size(S), AbelianInvariants(S), Size(Omega(S, 2, 1)), Size(DerivedSubgroup(S)), Exponent(S)]);
od;
Print("M-intermediates ", ids, "\n");
# overgroups of N
h2 := NaturalHomomorphismByNormalSubgroup(P, N);
Q2 := Image(h2);
Print("P/N image ", AbelianInvariants(Q2), " size ", Size(Q2), "\n");
if Size(Q2) = 4 then
  subs2 := MaximalSubgroups(Q2);
  ids2 := [];
  for s in subs2 do
    S := PreImage(h2, s);
    Add(ids2, [Size(S), AbelianInvariants(S), Size(Omega(S, 2, 1)), Size(DerivedSubgroup(S)), Exponent(S)]);
  od;
  Print("N-overgroups ", ids2, "\n");
fi;
Print("DIAG done\n");
QUIT;
