# Screen centre-matched order-16384 quotients by 13 cheap evaluator invariants.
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
N := Kernel(nu0);
Ag := Agemo(DerivedSubgroup(N), 2, 1);
cent := Centre(Q);
pc := Pcgs(cent);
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
sig := GroupHomomorphismByImages(Q, Q, [qa, qb, qu], [qb, (qa * qb)^-1, qu * qa^2]);
Inv := function(GG)
  local Z, D;
  Z := Centre(GG); D := DerivedSubgroup(GG);
  return [Size(GG), AbelianInvariants(GG), AbelianInvariants(Z), List(LowerCentralSeries(GG), Size),
          List(DerivedSeries(GG), Size), Exponent(GG), RankPGroup(GG), AbelianInvariants(D),
          AbelianInvariants(FrattiniSubgroup(GG)), List(UpperCentralSeries(GG), Size),
          Size(Omega(GG, 2, 1)), Size(Agemo(GG, 2, 1)), AbelianInvariants(Centralizer(GG, D))];
end;
Match := function(a, b) return Number([1..Length(a)], i -> a[i] = b[i]) / Length(a); end;
base := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L3/yes_leaf_O3_I_na/";
n := 0; best := 0;
for H in subs do
  n := n + 1;
  hom := NaturalHomomorphismByNormalSubgroup(Q, H);
  P := Image(hom);
  a := Image(hom, qa); b := Image(hom, qb); u := Image(hom, qu);
  phi := GroupHomomorphismByImages(P, C4, [a, b, u], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [a, b, u], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail then continue; fi;
  M2 := Kernel(phi); N2 := Kernel(nu);
  if Size(Centre(M2)) <> Size(Centre(N2)) then continue; fi;
  if IsElementaryAbelian(DerivedSubgroup(N2)) then continue; fi;
  iM := Inv(M2); iN := Inv(N2);
  mn := Match(iM, iN);
  # the three index-2 overgroups containing N: kernels of the three nonzero maps P/N -> C2
  # P/N = <aN, bN>. Overgroups are <N,a>, <N,b>, <N,ab>.
  Gs := [ClosureGroup(N2, a), ClosureGroup(N2, b), ClosureGroup(N2, a*b)];
  iv := List(Gs, Inv);
  gm := (Match(iv[1], iv[2]) + Match(iv[1], iv[3]) + Match(iv[2], iv[3])) / 3;
  sc := 10 + 45 * mn + 45 * gm;
  Print("n=", n, " mn=", mn, " gm=", gm, " sc=", sc,
        " exp=", [Exponent(M2), Exponent(N2)],
        " cl=", [NilpotencyClassOfGroup(M2), NilpotencyClassOfGroup(N2)], "\n");
  if sc > best then
    best := sc;
    PrintTo(Concatenation(base, "code_bestscreen.txt"), CodePcGroup(P));
    Print("  saved best\n");
  fi;
od;
Print("BEST ", best, "\nDONE18\n");
QUIT;
