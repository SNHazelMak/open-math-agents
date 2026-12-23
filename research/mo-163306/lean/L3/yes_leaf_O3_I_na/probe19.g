# Kill the order-8 coset elements sigma-invariantly (a^4=b^4=(ab)^4=1) and see what survives.
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;
rels := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^4, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^8, fa^2 * fu^-4];
all := []; wu := fa^2;
for r in rels do
  s := r;
  for i in [1..3] do
    Add(all, s);
    s := MappedWord(s, [fa, fb, fu], [fb, (fa * fb)^-1, fu * wu]);
  od;
od;
G := F / all;
for cl in [4, 5, 6] do
  ep := EpimorphismPGroup(G, 2, cl);
  Q := Image(ep);
  qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
  phi := GroupHomomorphismByImages(Q, C4, [qa, qb, qu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
  Print("cl=", cl, " |Q|=", Size(Q));
  if phi = fail or nu = fail then Print(" badhoms\n"); continue; fi;
  M := Kernel(phi); N := Kernel(nu); Np := DerivedSubgroup(N);
  Print(" |M|=", Size(M), " |N|=", Size(N),
        " abM=", AbelianInvariants(M), " abN=", AbelianInvariants(N),
        " Z=", [Size(Centre(M)), Size(Centre(N)), Size(Centre(Q))],
        " exp=", [Exponent(M), Exponent(N)],
        " clMN=", [NilpotencyClassOfGroup(M), NilpotencyClassOfGroup(N)],
        " elemN'=", IsElementaryAbelian(Np), " expN'=", Exponent(Np),
        " |N'|=", Size(Np), "\n");
od;
Print("DONE19\n");
QUIT;
