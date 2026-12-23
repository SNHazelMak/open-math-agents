SizeScreen([8000, 24]);
F := FreeGroup("a","b","t");
a := F.1;; b := F.2;; t := F.3;;
sig := GroupHomomorphismByImages(F, F, [a,b,t], [b, (a*b)^-1, t]);
orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

TestRels := function(tag, rels, cls)
  local Q, ep, P, pa, pb, pt, phi, nu, M, N, t0;
  t0 := Runtime();
  Q := F / rels;
  ep := EpimorphismPGroup(Q, 2, cls);
  P := Image(ep);
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pt := Image(ep, Q.3);
  Print(tag, " |P|=", Size(P), " cls=", NilpotencyClassOfGroup(P),
        " d=", Length(AbelianInvariants(P)), " Pab=", AbelianInvariants(P),
        " ms=", Runtime()-t0);
  if Size(P) > 2^20 or Size(P) < 32 then
    Print(" SKIP\n"); return fail;
  fi;
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pt], [One(C4), One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pt], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(" BADQUOT\n"); return fail;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(" Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " cM=", NilpotencyClassOfGroup(M), " cN=", NilpotencyClassOfGroup(N),
        " dM=", Length(AbelianInvariants(M)), " dN=", Length(AbelianInvariants(N)),
        " EXP M/N ", Exponent(M), "/", Exponent(N),
        " Z ", Size(Centre(M)), "/", Size(Centre(N)), "\n");
  if AbelianInvariants(M) = AbelianInvariants(N) then
    Print("  ABMATCH ", tag, "\n");
  fi;
  return P;
end;

# inversion: t inverts a,b,ab
Rinv := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a));
# inversion + a^4=1
Rinv4 := Concatenation(orb(a^4), [t^4], orb(t^-1*a*t*a));
# t centralizes a,b and a^4 = t^4? a^4 in D, t^4 in D
Rcent := Concatenation(orb(a^8), [t^8], orb(Comm(a,t)));
# a^2 = [a,b]^2 style: force squares into derived via [a,b]
# dihedral on V4 only, t^2 central
Rsq := Concatenation(orb(a^4), [t^4], orb(a^2*Comm(a,b)));
# Heisenberg-like: [a,t] central order 2, via ([a,t])^2=1 and [[a,t],*]=1 is automatic at low class
Rheis := Concatenation(orb(a^4), [t^4], orb(Comm(a,t)^2), orb(Comm(a,b)^2));
# a^4 = [a,t]^2  (square of commutator equals fourth power)
Rcomp := Concatenation(orb(a^8), [t^8], orb(a^4*Comm(a,t)^-2));
# t^2 = [a,b] * a^2 ? illegal coset. instead t^4=[a,b]
Rt4c := Concatenation(orb(a^4), [t^8], orb(Comm(a,b)), [t^4*Comm(a,b)]);
# inversion of order 4 elements: (at)^2 central
Rdih2 := Concatenation(orb(a^8), [t^4], orb((a*t)^2*a^-2*t^-2));
# force a^2 into N' by a^2=[t, a^2] wait a^2=[t,b]
Rcross := Concatenation(orb(a^8), [t^4], orb(a^2*Comm(t,b)^-1));
# class-raising: [[a,b],t] = a^4
Rlift := Concatenation(orb(a^8), [t^4], orb(Comm(Comm(a,b),t)*a^-4));
# modular group of order 16 style on <a,t>: a^t = a^5 = a*a^4, with a^8=1
Rmod := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a^-5));
# a^t = a^{-1} * b^2  (twisted inversion, sigma-closed via orb)
Rtwist := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a*b^-2));
# both inversion and a^2 = [b, something already in orb]
Rinvc := Concatenation(orb(a^8), [t^4], orb(t^-1*a*t*a), orb(Comm(a,b)^2));
# kill high powers harder
Rhard := Concatenation(orb(a^4), [t^4], orb(t^-1*a*t*a), orb(Comm(a,b)^2), orb(Comm(a,t)^2));

for cls in [4, 5] do
  TestRels(Concatenation("inv", String(cls)), Rinv, cls);
  TestRels(Concatenation("inv4", String(cls)), Rinv4, cls);
  TestRels(Concatenation("cent", String(cls)), Rcent, cls);
  TestRels(Concatenation("sq", String(cls)), Rsq, cls);
  TestRels(Concatenation("heis", String(cls)), Rheis, cls);
  TestRels(Concatenation("comp", String(cls)), Rcomp, cls);
  TestRels(Concatenation("t4c", String(cls)), Rt4c, cls);
  TestRels(Concatenation("dih2", String(cls)), Rdih2, cls);
  TestRels(Concatenation("cross", String(cls)), Rcross, cls);
  TestRels(Concatenation("lift", String(cls)), Rlift, cls);
  TestRels(Concatenation("mod", String(cls)), Rmod, cls);
  TestRels(Concatenation("twist", String(cls)), Rtwist, cls);
  TestRels(Concatenation("invc", String(cls)), Rinvc, cls);
  TestRels(Concatenation("hard", String(cls)), Rhard, cls);
od;
QUIT;
