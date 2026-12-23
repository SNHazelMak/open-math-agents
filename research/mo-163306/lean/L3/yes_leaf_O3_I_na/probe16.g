# Probe 16: central order-4 quotients that miss (N')^2.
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
Print("order4 complements of Ag in Z: ", Length(subs), "\n");
# also index 2 in Z is order 8; they all meet Ag. skip.
sig := GroupHomomorphismByImages(Q, Q, [qa, qb, qu], [qb, (qa * qb)^-1, qu * qa^2]);
n := 0; best := "";
for H in subs do
  # prefer sigma-invariant
  inv := ForAll(GeneratorsOfGroup(H), x -> Image(sig, x) in H);
  n := n + 1;
  if n > 20 and not inv then continue; fi;
  hom := NaturalHomomorphismByNormalSubgroup(Q, H);
  P := Image(hom);
  a := Image(hom, qa); b := Image(hom, qb); u := Image(hom, qu);
  phi := GroupHomomorphismByImages(P, C4, [a, b, u], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [a, b, u], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail then continue; fi;
  M2 := Kernel(phi); N2 := Kernel(nu); Np2 := DerivedSubgroup(N2);
  line := Concatenation(String(n), " inv=", String(inv),
        " elem=", String(IsElementaryAbelian(Np2)),
        " expN'=", String(Exponent(Np2)),
        " idx=", String(Index(N2, Np2)),
        " abEq=", String(AbelianInvariants(M2) = AbelianInvariants(N2)),
        " Z=", String([Size(Centre(M2)), Size(Centre(N2))]),
        " exp=", String([Exponent(M2), Exponent(N2)]),
        " cl=", String([NilpotencyClassOfGroup(M2), NilpotencyClassOfGroup(N2)]));
  Print(line, "\n");
  if not IsElementaryAbelian(Np2) and AbelianInvariants(M2) = AbelianInvariants(N2)
     and Size(Centre(M2)) = Size(Centre(N2)) then
    Print("  HIT ", CodePcGroup(P), "\n");
  fi;
  if n >= 12 and not inv then break; fi;
od;
Print("DONE16\n");
QUIT;
