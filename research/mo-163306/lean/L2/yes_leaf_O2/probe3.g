SizeScreen([4000, 24]);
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
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pt], [One(C4), One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pt], [v4[1], v4[2], One(V4)]);
  Print(tag, " |P|=", Size(P), " clsP=", NilpotencyClassOfGroup(P),
        " d=", Length(AbelianInvariants(P)), " ab=", AbelianInvariants(P),
        " |P'|=", Size(DerivedSubgroup(P)), " ms=", Runtime()-t0);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    Print(" BADQUOT\n"); return fail;
  fi;
  M := Kernel(phi); N := Kernel(nu);
  Print(" |M|=", Size(M), " |N|=", Size(N),
        " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
        " |M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " cM=", NilpotencyClassOfGroup(M), " cN=", NilpotencyClassOfGroup(N),
        " MN=", Size(ClosureGroup(M, N)) = Size(P), "\n");
  return P;
end;

# sigma-closed family. t^4, a^8 orbit, mixed commutator powers.
R1 := Concatenation(orb(a^8), [t^4], orb(Comm(a,t)^2), orb(Comm(a,b)^2));
TestRels("R1c4", R1, 4);
TestRels("R1c5", R1, 5);
QUIT;
