# Save two order-16384 quotients: sigma-invariant, and first centre-matched.
SizeScreen([20000, 24]);
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;
rels := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
all := []; wu := fa^2;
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
nu0 := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
Ag := Agemo(DerivedSubgroup(Kernel(nu0)), 2, 1);
cent := Centre(Q);
pc := Pcgs(cent);
sig := GroupHomomorphismByImages(Q, Q, [qa, qb, qu], [qb, (qa * qb)^-1, qu * qa^2]);
vecs := List([1..15], m -> Product([1..4], i -> pc[i]^(QuoInt(m, 2^(i-1)) mod 2)));
subs := [];
for i in [1..15] do
  for j in [i+1..15] do
    if vecs[j] in Group(vecs[i]) then continue; fi;
    H := Group(vecs[i], vecs[j]);
    if Size(H) = 4 and Size(Intersection(H, Ag)) = 1 and not ForAny(subs, K -> K = H) then
      Add(subs, H);
    fi;
  od;
od;
base := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L3/yes_leaf_O3_I_na/";
n := 0; saved := 0;
for H in subs do
  n := n + 1;
  inv := ForAll(GeneratorsOfGroup(H), x -> Image(sig, x) in H);
  hom := NaturalHomomorphismByNormalSubgroup(Q, H);
  P := Image(hom);
  a := Image(hom, qa); b := Image(hom, qb); u := Image(hom, qu);
  phi := GroupHomomorphismByImages(P, C4, [a, b, u], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [a, b, u], [v4[1], v4[2], One(V4)]);
  M2 := Kernel(phi); N2 := Kernel(nu);
  zmatch := Size(Centre(M2)) = Size(Centre(N2));
  if inv or (zmatch and saved < 1) then
    tag := "inv";
    if zmatch then tag := "zmatch"; saved := saved + 1; fi;
    PrintTo(Concatenation(base, "code_", tag, ".txt"), CodePcGroup(P));
    Print("saved ", tag, " n=", n, " |P|=", Size(P), " Z=", [Size(Centre(M2)), Size(Centre(N2))], "\n");
  fi;
  if saved >= 1 and ForAny(subs, K -> ForAll(GeneratorsOfGroup(K), x -> Image(sig, x) in K)) then
    # both kinds requested; stop once the invariant one has been passed and zmatch saved
    if n >= 4 and saved >= 1 then break; fi;
  fi;
od;
Print("DONE17\n");
QUIT;
