# Probe 14: where do order-4 derived elements live, and can a relator keep them?
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
F := FreeGroup("a", "b", "u");; fa := F.1;; fb := F.2;; fu := F.3;;
Cm := function(x, y) return x^-1 * y^-1 * x * y; end;;

Try := function(name, rels, cls)
  local all, r, s, i, G, ep, Q, qa, qb, qu, phi, nu, M, N, Np;
  all := [];
  for r in rels do
    s := r;
    for i in [1..3] do
      Add(all, s);
      s := MappedWord(s, [fa, fb, fu], [fb, (fa * fb)^-1, fu * fa^2]);
    od;
  od;
  G := F / all;
  ep := EpimorphismPGroup(G, 2, cls);
  Q := Image(ep);
  Print(name, " |P|=", Size(Q));
  if Size(Q) < 32 or Size(Q) > 2^16 then Print(" skip\n"); return; fi;
  qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
  phi := GroupHomomorphismByImages(Q, C4, [qa, qb, qu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(Q, V4, [qa, qb, qu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail then Print(" badq\n"); return; fi;
  M := Kernel(phi); N := Kernel(nu);
  Np := DerivedSubgroup(N);
  Print(" d=", RankPGroup(Q),
        " elemN'=", IsElementaryAbelian(Np), " expN'=", Exponent(Np),
        " |N/N'|=", Index(N, Np),
        " abEq=", AbelianInvariants(M) = AbelianInvariants(N),
        " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " Z=", [Size(Centre(M)), Size(Centre(N)), Size(Centre(Q))],
        " exp=", [Exponent(M), Exponent(N)],
        " cl=", [NilpotencyClassOfGroup(M), NilpotencyClassOfGroup(N)], "\n");
end;

base := [Cm(fa^2, fb), Cm(fa, fu)^2, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
Print("=== parent class 5 derived ===\n");
Try("parent5", base, 5);
# replace [a,u]^2 by [a,u]^4 so a commutator may have order 4
rel2 := [Cm(fa^2, fb), Cm(fa, fu)^4, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
Try("comm4", rel2, 4);
# drop the commutator-square relation entirely, class 3 only
rel3 := [Cm(fa^2, fb), fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
Try("nocomm", rel3, 3);
# force a square of a commutator to be nontrivial: [a,u]^2 = a^4, with a^2=u^4
rel4 := [Cm(fa^2, fb), Cm(fa, fu)^2 * fa^-4, fa^8, fu^4 * fa^2 * fb^2, Cm(fa, fb)^4, fu^16, fa^2 * fu^-4];
Try("commSq", rel4, 4);
Print("DONE14\n");
QUIT;
