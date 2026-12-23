SizeScreen([8000, 24]);
F := FreeGroup("a","b","u");
a := F.1;; b := F.2;; u := F.3;;
sig := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

O2Test := function(tag, rels, cls)
  local Q, ep, P, pa, pb, pu, phi, nu, M, N;
  Q := F / rels;
  ep := EpimorphismPGroup(Q, 2, cls);
  P := Image(ep);
  Print(tag, " |P|=", Size(P));
  if Size(P) > 2^18 or Size(P) < 128 then
    Print(" SKIP\n"); return fail;
  fi;
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pu := Image(ep, Q.3);
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(" BADQUOT cls=", NilpotencyClassOfGroup(P), " ab=", AbelianInvariants(P), "\n");
    return fail;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(" cls=", NilpotencyClassOfGroup(P), " Pab=", AbelianInvariants(P),
        " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " cN=", NilpotencyClassOfGroup(N), " expM/N=", Exponent(M), "/", Exponent(N));
  if AbelianInvariants(M) = AbelianInvariants(N) then
    Print(" **ABMATCH**");
  elif Length(AbelianInvariants(M)) = Length(AbelianInvariants(N)) then
    Print(" **RANKMATCH**");
  fi;
  Print("\n");
  return P;
end;

# twist: u conjugates a to a*b^2. Vary powers and extra relators.
tw := orb(u^-1*a*u*a^-1*b^-2);
tw5 := orb(u^-1*a*u*a^-5);
tw3 := orb(u^-1*a*u*a^-1*Comm(a,b));
twc := orb(u^-1*a*u*a*b^-2); # inversion times b^2

cands := [
  ["T1", Concatenation(orb(a^16), [u^8], tw), 5],
  ["T2", Concatenation(orb(a^16), [u^16], tw), 5],
  ["T3", Concatenation(orb(a^8), [u^16], tw), 5],
  ["T4", Concatenation(orb(a^16), [u^8], tw, orb(Comm(a,b)^4)), 5],
  ["T5", Concatenation(orb(a^16), [u^8], tw, orb(Comm(a,u)^2)), 5],
  ["T6", Concatenation(orb(a^16), [u^8], tw, orb(Comm(a,b)^2)), 4],
  ["T7", Concatenation(orb(a^32), [u^8], tw), 5],
  ["T8", Concatenation(orb(a^16), [u^8], tw5), 5],
  ["T9", Concatenation(orb(a^16), [u^8], tw3), 5],
  ["T10", Concatenation(orb(a^16), [u^8], twc), 5],
  ["T11", Concatenation(orb(a^8), [u^4], tw, orb(a^4*u^-4)), 5],
  ["T12", Concatenation(orb(a^16), [u^8], tw, orb(a^4*Comm(a,u)^-2)), 5],
  ["T13", Concatenation(orb(a^8), [u^8], tw, orb(Comm(a,u)^4)), 6],
  ["T14", Concatenation([u^4], tw, orb(a^4)), 5],
  ["T15", Concatenation(orb(a^16), [u^4], tw, orb(Comm(a^2,b))), 5]
];
for c in cands do
  O2Test(c[1], c[2], c[3]);
od;
QUIT;
