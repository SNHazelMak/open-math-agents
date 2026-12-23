SizeScreen([4000, 20]);
F := FreeGroup("a","b","t");
a := F.1;; b := F.2;; t := F.3;;
sig := GroupHomomorphismByImages(F, F, [a,b,t], [b, (a*b)^-1, t]);
orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

Build := function(rels, cls)
  local Q, ep, P, pa, pb, pt, phi, nu;
  Q := F / rels;
  ep := EpimorphismPGroup(Q, 2, cls);
  P := Image(ep);
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pt := Image(ep, Q.3);
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pt], [One(C4), One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pt], [v4[1], v4[2], One(V4)]);
  return rec(P := P, a := pa, b := pb, t := pt, M := Kernel(phi), N := Kernel(nu));
end;

Diag := function(tag, R)
  local r, P, M, N, phiM, phiN, gens, g, im, w;
  r := R;
  P := r.P; M := r.M; N := r.N;
  Print("==== ", tag, " |P|=", Size(P), "\n");
  Print("Mab ", AbelianInvariants(M), " Nab ", AbelianInvariants(N), "\n");
  Print("PhiM ", Size(FrattiniSubgroup(M)), " PhiN ", Size(FrattiniSubgroup(N)),
        " D ", Size(Intersection(M, N)), "\n");
  phiM := NaturalHomomorphismByNormalSubgroup(M, FrattiniSubgroup(M));
  phiN := NaturalHomomorphismByNormalSubgroup(N, FrattiniSubgroup(N));
  gens := [r.a, r.b, r.t, r.a^2, r.b^2, (r.a*r.b)^2, r.t^2, r.t^4,
           Comm(r.a,r.b), Comm(r.a,r.t), Comm(r.b,r.t), Comm(r.a,r.b)^2];
  for g in gens do
    w := "g";
    Print("  inM ", g in M, " inN ", g in N,
          " inPhiM ", g in M and g in FrattiniSubgroup(M),
          " inPhiN ", g in N and g in FrattiniSubgroup(N),
          " ord ", Order(g), "\n");
  od;
  Print("dM ", Length(IndependentGeneratorsOfAbelianGroup(Image(phiM))),
        " dN ", Length(IndependentGeneratorsOfAbelianGroup(Image(phiN))), "\n");
  # which of a^2, b^2, t^2, [a,b], [a,t] generate extra in N/PhiN
  Print("N/Phi gens from words:\n");
  for g in [r.t, r.t^2, r.a^2, r.b^2, Comm(r.a,r.b), Comm(r.a,r.t), Comm(r.b,r.t), r.a^4, r.t^4] do
    if g in N then
      Print("  ord mod PhiN ", Order(Image(phiN, g)), " ord ", Order(g), "\n");
    else
      Print("  not in N ord ", Order(g), "\n");
    fi;
  od;
end;

Rtwist := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a*b^-2));
Rmod := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a^-5));
Rinv := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a));
Diag("twist4", Build(Rtwist, 4));
Diag("mod4", Build(Rmod, 4));
Diag("inv4", Build(Rinv, 4));
QUIT;
