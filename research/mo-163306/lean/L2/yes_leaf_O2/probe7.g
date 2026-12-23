SizeScreen([8000, 24]);
F := FreeGroup("a","b","u");
a := F.1;; b := F.2;; u := F.3;;
sig := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

# mode 1: pure coordinates a,b in M, u generates C4
# mode 2: mixed, a |-> c4^2, b |-> 1, u |-> c4   (r10 slicing)
O2Test := function(tag, rels, cls, mode)
  local Q, ep, P, pa, pb, pu, phi, nu, M, N, imgs;
  Q := F / rels;
  ep := EpimorphismPGroup(Q, 2, cls);
  P := Image(ep);
  if Size(P) > 2^18 or Size(P) < 64 then
    Print(tag, " |P|=", Size(P), " SKIP\n"); return;
  fi;
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pu := Image(ep, Q.3);
  if mode = 1 then imgs := [One(C4), One(C4), c4];
  else imgs := [c4^2, One(C4), c4]; fi;
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], imgs);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(tag, " |P|=", Size(P), " BADQUOT\n"); return;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(tag, " |P|=", Size(P), " cls=", NilpotencyClassOfGroup(P),
        " Pab=", AbelianInvariants(P),
        " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " cM=", NilpotencyClassOfGroup(M), " cN=", NilpotencyClassOfGroup(N),
        " dM=", Length(AbelianInvariants(M)), " dN=", Length(AbelianInvariants(N)));
  if AbelianInvariants(M) = AbelianInvariants(N) then Print("  **ABMATCH**"); fi;
  Print("\n");
end;

base := function(extra)
  return Concatenation(orb(a^8), [u^8], extra);
end;

families := [
  ["pure-t2comm", Concatenation(orb(a^8), [u^4], [u^2*Comm(a,b)^-1]), 1],
  ["mix-t2comm", Concatenation(orb(a^8), [u^8], [u^2*Comm(a,b)^-1]), 2],
  ["mix-u4comm", Concatenation(orb(a^8), [u^8], [u^4*Comm(a,b)^-1]), 2],
  ["mix-a2u2", Concatenation(orb(a^8), [u^8], orb(a^2*u^-2)), 2],
  ["mix-a2comm", Concatenation(orb(a^8), [u^4], orb(a^2*Comm(a,u)^-1)), 2],
  ["mix-inv", Concatenation(orb(a^8), [u^4], orb(u^-1*a*u*a)), 2],
  ["mix-mod", Concatenation(orb(a^8), [u^4], orb(u^-1*a*u*a^-5)), 2],
  ["mix-sq", Concatenation(orb(a^4), [u^4], orb(a^2*Comm(a,b))), 2],
  ["mix-hard", Concatenation(orb(a^8), [u^4], orb(Comm(a,u)^2), orb(Comm(a,b)^2), orb(a^4)), 2],
  ["mix-s8like", Concatenation(orb(Comm(a^2,b)), orb(Comm(a,u)^2), orb(a^8), [u^4*a^2*b^2], orb(Comm(a,b)^4), [u^16]), 2],
  ["mix-fuse", Concatenation(orb(a^8), [u^4], orb(a^2*Comm(b,u)^-1*u^-2)), 2],
  ["mix-c4inD", Concatenation(orb(a^8), [u^4], orb(Comm(a,b)*u^-4)), 2],
  ["pure-c4inD", Concatenation(orb(a^8), [u^4], orb(Comm(a,b)*u^-4)), 1],
  ["mix-both", Concatenation(orb(a^8), [u^8], orb(u^-1*a*u*a^-1*b^-2), orb(Comm(a,b)^2)), 2]
];

for cls in [4, 5] do
  for fam in families do
    O2Test(Concatenation(fam[1], "c", String(cls)), fam[2], cls, fam[3]);
  od;
od;
QUIT;
