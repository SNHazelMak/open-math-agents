# Probe 15: quotient the class-5 parent by a normal subgroup that misses (N')^2.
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
phi0 := GroupHomomorphismByImages(Q, C4, [qa, qb, qu], [c4^2, One(C4), c4]);
nu0 := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
N := Kernel(nu0);
Np := DerivedSubgroup(N);
Ag := Agemo(Np, 2, 1);
Print("|N'|=", Size(Np), " exp=", Exponent(Np), " |(N')^2|=", Size(Ag),
      " |Z|=", Size(Centre(Q)), " Ag in Z ", IsSubset(Centre(Q), Ag), "\n");
# characteristic subgroups and their intersection with Ag
for name in ["Z", "P'", "gamma4", "gamma5", "OmegaZ"] do
  if name = "Z" then H := Centre(Q);
  elif name = "P'" then H := DerivedSubgroup(Q);
  elif name = "gamma4" then H := LowerCentralSeries(Q)[4];
  elif name = "gamma5" then H := LowerCentralSeries(Q)[5];
  elif name = "OmegaZ" then H := Omega(Centre(Q), 2, 1);
  fi;
  Print(name, " |H|=", Size(H), " |H meet Ag|=", Size(Intersection(H, Ag)), "\n");
od;
# subgroups of Z of order 4 and 8 that miss Ag, sigma-invariant if possible
sig := GroupHomomorphismByImages(Q, Q, [qa, qb, qu], [qb, (qa * qb)^-1, qu * qa^2]);
cent := Centre(Q);
pc := Pcgs(cent);
# generate sigma-invariant subgroups from orbits, skip those meeting Ag nontrivially
cands := [];
for x in pc do
  if x in Ag then continue; fi;
  orb := [x]; y := Image(sig, x);
  while y <> x do Add(orb, y); y := Image(sig, y); od;
  H := Subgroup(Q, orb);
  if Size(Intersection(H, Ag)) = 1 and Size(H) in [2, 4, 8] then
    if not ForAny(cands, K -> K = H) then Add(cands, H); fi;
  fi;
od;
Print("miss Ag orbit subs ", List(cands, Size), "\n");
Report := function(name, H)
  local hom, P, a, b, u, phi, nu, M2, N2, Np2;
  if not IsNormal(Q, H) then Print(name, " not normal\n"); return; fi;
  hom := NaturalHomomorphismByNormalSubgroup(Q, H);
  P := Image(hom);
  if Size(P) < 8192 or Size(P) > 16384 then Print(name, " size ", Size(P), "\n"); return; fi;
  a := Image(hom, qa); b := Image(hom, qb); u := Image(hom, qu);
  phi := GroupHomomorphismByImages(P, C4, [a, b, u], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [a, b, u], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail then Print(name, " badq\n"); return; fi;
  M2 := Kernel(phi); N2 := Kernel(nu); Np2 := DerivedSubgroup(N2);
  Print(name, " |P|=", Size(P),
        " elem=", IsElementaryAbelian(Np2), " expN'=", Exponent(Np2),
        " |N/N'|=", Index(N2, Np2),
        " abEq=", AbelianInvariants(M2) = AbelianInvariants(N2),
        " Z=", [Size(Centre(M2)), Size(Centre(N2))],
        " exp=", [Exponent(M2), Exponent(N2)],
        " cl=", [NilpotencyClassOfGroup(M2), NilpotencyClassOfGroup(N2)], "\n");
  if not IsElementaryAbelian(Np2) and AbelianInvariants(M2) = AbelianInvariants(N2) then
    Print("  CODE ", CodePcGroup(P), "\n");
  fi;
end;
for H in cands do Report(Concatenation("orb", String(Size(H))), H); od;
# also quotient by a complement of Ag inside gamma5 or Z if small
g5 := LowerCentralSeries(Q)[5];
Print("|gamma5|=", Size(g5), " |g5 meet Ag|=", Size(Intersection(g5, Ag)), "\n");
if Size(g5) in [4, 8, 16] and Size(Intersection(g5, Ag)) = 1 then
  Report("gamma5", g5);
fi;
Print("DONE15\n");
QUIT;
