SizeScreen([4000, 20]);
F := FreeGroup("a","b","u");
a := F.1;; b := F.2;; u := F.3;;
sig := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
tw := orb(u^-1*a*u*a^-1*b^-2);
base := Concatenation(orb(a^16), [u^16], tw);

O2One := function(tag, extra)
  local Q, ep, P, pa, pb, pu, phi, nu, M, N;
  Q := F / Concatenation(base, extra);
  ep := EpimorphismPGroup(Q, 2, 5);
  P := Image(ep);
  Print(tag, " |P|=", Size(P));
  if Size(P) > 2^16 or Size(P) < 256 then Print(" SKIP\n"); return; fi;
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pu := Image(ep, Q.3);
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(" BAD\n"); return;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(" Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)));
  if AbelianInvariants(M) = AbelianInvariants(N) then Print(" **AB**"); fi;
  Print("\n");
end;

# non-orbit relators aimed at the factor-2 gap of the rank-matched family
O2One("e1", [b^8*u^-8]);
O2One("e2", [b^4*u^-4]);
O2One("e3", [a^4*b^-2]);
O2One("e4", [Comm(b,u)*b^-2]);
O2One("e5", [Comm(a,b)*u^-4]);
O2One("e6", [b^2*Comm(a,u)^-1]);
O2One("e7", [u^4*a^-4]);
O2One("e8", [b^8*a^-4]);
QUIT;
