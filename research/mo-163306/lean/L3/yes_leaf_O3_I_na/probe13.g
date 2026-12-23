# Probe 13: which sigma-orbit quotients survive the elementary-N' filter?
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
sig := GroupHomomorphismByImages(Q, Q, [qa, qb, qu], [qb, (qa * qb)^-1, qu * qa^2]);
cent := Centre(Q);
pc := Pcgs(cent);
inv := [];
for x in pc do
  orb := [x]; y := Image(sig, x);
  while y <> x do Add(orb, y); y := Image(sig, y); od;
  H := Subgroup(Q, orb);
  if not ForAny(inv, K -> K = H) then Add(inv, H); fi;
od;
base := ShallowCopy(inv);
for i in [1..Length(base)] do
  for j in [i+1..Length(base)] do
    H := ClosureGroup(base[i], base[j]);
    if Size(H) <= 8 and not ForAny(inv, K -> K = H) then Add(inv, H); fi;
  od;
od;
# also P'' and characteristic pieces inside the centre
Add(inv, DerivedSubgroup(DerivedSubgroup(Q)));
Add(inv, Omega(Centre(Q), 2, 1));
n := 0;
for H in inv do
  if not IsNormal(Q, H) or Size(H) < 2 then continue; fi;
  ord := Size(Q) / Size(H);
  if ord < 8192 or ord > 16384 then continue; fi;
  n := n + 1;
  hom := NaturalHomomorphismByNormalSubgroup(Q, H);
  P := Image(hom);
  a := Image(hom, qa); b := Image(hom, qb); u := Image(hom, qu);
  phi := GroupHomomorphismByImages(P, C4, [a, b, u], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [a, b, u], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail then Print(n, " badq\n"); continue; fi;
  M := Kernel(phi); N := Kernel(nu);
  Np := DerivedSubgroup(N);
  elem := IsElementaryAbelian(Np);
  idx := Index(N, Np);
  Print(n, " |P|=", Size(P), " |H|=", Size(H),
        " elemN'=", elem, " |N/N'|=", idx,
        " |N'|=", Size(Np), " expN'=", Exponent(Np),
        " Z=", [Size(Centre(M)), Size(Centre(N))],
        " abEq=", AbelianInvariants(M) = AbelianInvariants(N),
        " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " cl=", [NilpotencyClassOfGroup(M), NilpotencyClassOfGroup(N)],
        " exp=", [Exponent(M), Exponent(N)], "\n");
  if (not elem or idx >= 64) and AbelianInvariants(M) = AbelianInvariants(N)
     and Size(Centre(M)) = Size(Centre(N)) then
    Print("  SAVE ", CodePcGroup(P), "\n");
  fi;
od;
Print("DONE13\n");
QUIT;
