SizeScreen([6000, 24]);
F := FreeGroup("a","b","u");
fa := F.1;; fb := F.2;; fu := F.3;;
# twisted sigma u |-> u*a^2, as in the r10 s8 tag (WUL index 2)
sg := function(w)
  return MappedWord(w, [fa,fb,fu], [fb, (fa*fb)^-1, fu*fa^2]);
end;
orb := function(w) return [w, sg(w), sg(sg(w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;

baseR := Concatenation(
  orb(Comm(fa^2, fb)),
  orb(Comm(fa, fu)^2),
  orb(fa^8),
  [fu^4*fa^2*fb^2],
  orb(Comm(fa, fb)^4),
  [fu^16]);

O2Try := function(tag, extra, cls)
  local Q, ep, P, pa, pb, pu, phi, nu, M, N;
  Q := F / Concatenation(baseR, extra);
  ep := EpimorphismPGroup(Q, 2, cls);
  P := Image(ep);
  Print(tag, " |P|=", Size(P));
  if Size(P) > 2^16 or Size(P) < 512 then Print(" SKIP\n"); return; fi;
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pu := Image(ep, Q.3);
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(" BAD ab=", AbelianInvariants(P), "\n"); return;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(" Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " dN=", Length(AbelianInvariants(N)), " cN=", NilpotencyClassOfGroup(N));
  if AbelianInvariants(M) = AbelianInvariants(N) then Print(" **AB**"); fi;
  Print("\n");
end;

Print("plain class4\n");
O2Try("plain", [], 4);
# force a^2 into a commutator, twisted-orbit closed
O2Try("a2comm", orb(fa^2*Comm(fu, fb)^-1), 4);
O2Try("a4u4", orb(fa^4*fu^-4), 4);
O2Try("comm4", orb(Comm(fa, fu)^4), 4);
O2Try("a2b2", orb(fa^2*fb^-2), 4);
QUIT;
