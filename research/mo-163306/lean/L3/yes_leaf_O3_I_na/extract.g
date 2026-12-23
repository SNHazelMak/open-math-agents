# Extract the order-8192 P'' quotient and write a candidate file.
log := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L3/yes_leaf_O3_I_na/extract_log.txt";
out := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L3/yes_leaf_O3_I_na/cand_code.txt";
PrintTo(log, "start\n");
F := FreeGroup("a", "b", "u");;
fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;
rels := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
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
AppendTo(log, "pres ", Length(all), "\n");
ep := EpimorphismPGroup(G, 2, 5);
Q := Image(ep);
AppendTo(log, "order ", Size(Q), "\n");
H := DerivedSubgroup(DerivedSubgroup(Q));
AppendTo(log, "Ppp ", Size(H), "\n");
hom := NaturalHomomorphismByNormalSubgroup(Q, H);
P := Image(hom);
AppendTo(log, "quot ", Size(P), "\n");
code := CodePcGroup(P);
PrintTo(out, code);
AppendTo(log, "code ", Length(code), "\nDONE\n");
QUIT;
