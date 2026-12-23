# Probe 7: extract the P'' quotient (order 8192) and compare M vs N invariants.
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;
rels := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
all := [];
for r in rels do
  s := r;
  for i in [1..3] do
    Add(all, s);
    s := MappedWord(s, [fa, fb, fu], [fb, (fa * fb)^-1, fu * s]);
  od;
od;
# wu was fa^2; the substitution above uses s which is wrong. Rebuild properly.
all := [];
wu := fa^2;
for r in rels do
  s := r;
  for i in [1..3] do
    Add(all, s);
    s := MappedWord(s, [fa, fb, fu], [fb, (fa * fb)^-1, fu * wu]);
  od;
od;
G := F / all;
ep := EpimorphismPGroup(G, 2, 5);
Q := Image(ep);
qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
H := DerivedSubgroup(DerivedSubgroup(Q));
Print("|P''|=", Size(H), "\n");
hom := NaturalHomomorphismByNormalSubgroup(Q, H);
P := Image(hom);
a := Image(hom, qa); b := Image(hom, qb); u := Image(hom, qu);
phi := GroupHomomorphismByImages(P, C4, [a, b, u], [c4^2, One(C4), c4]);
nu := GroupHomomorphismByImages(P, V4, [a, b, u], [v4[1], v4[2], One(V4)]);
M := Kernel(phi); N := Kernel(nu);
D := Intersection(M, N);
Gs := List([a, b, a * b], x -> ClosureGroup(N, x));
Inv13 := function(X)
  local Der;
  Der := DerivedSubgroup(X);
  return [Size(X), AbelianInvariants(X), AbelianInvariants(Centre(X)),
          List(LowerCentralSeries(X), Size), List(DerivedSeries(X), Size),
          Exponent(X), RankPGroup(X), AbelianInvariants(Der),
          AbelianInvariants(FrattiniSubgroup(X)), List(UpperCentralSeries(X), Size),
          Size(Omega(X, 2, 1)), Size(Agemo(X, 2, 1)),
          AbelianInvariants(Centralizer(X, Der))];
end;
Print("M13 ", Inv13(M), "\n");
Print("N13 ", Inv13(N), "\n");
Print("eq13 ", Inv13(M) = Inv13(N), "\n");
Print("G13\n");
for g in Gs do Print("  ", Inv13(g), "\n"); od;
Print("|Z(D)|=", Size(Centre(D)), " Dabel=", IsAbelian(D), " |D'|=", Size(DerivedSubgroup(D)), "\n");
Print("|P'|=", Size(DerivedSubgroup(P)), " classP=", NilpotencyClassOfGroup(P), "\n");
Print("M'meetN' ", Size(Intersection(DerivedSubgroup(M), DerivedSubgroup(N))), "\n");
Print("M'eqN' ", DerivedSubgroup(M) = DerivedSubgroup(N), "\n");
code := CodePcGroup(P);
PrintTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L3/yes_leaf_O3_I_na/cand_code.txt", code);
Print("code length ", Length(code), "\n");
Print("DONE\n");
QUIT;
