# Probe: sigma-closed 3-generator 2-quotients.
# sigma: a->b, b->c, c->a cycles the three overgroups of N=<Phi, abc>.
SizeScreen([4000, 24]);;
LoadPackage("nq");; # may fail; EpimorphismPGroup is built-in anyway

F := FreeGroup("a", "b", "c");;
a := F.1;; b := F.2;; c := F.3;;
sigma := GroupHomomorphismByImages(F, F, [a, b, c], [b, c, a]);;

SigmaOrbit := function(w)
  return [w, Image(sigma, w), Image(sigma, Image(sigma, w))];
end;

Close := function(rels)
  local r, o, s;
  s := [];
  for r in rels do
    for o in SigmaOrbit(r) do
      if not o in s and not o^-1 in s then Add(s, o); fi;
    od;
  od;
  return s;
end;

Probe := function(name, rels, class)
  local G, epi, P, phi, V, pc, N, ab, Np, Pp, t0;
  t0 := Runtime();
  Print("## ", name, " class ", class, "\n");
  G := F / Close(rels);
  epi := EpimorphismPGroup(G, 2, class);
  if epi = fail then Print("  fail\n"); return; fi;
  P := Image(epi);
  Print("  |P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
        " ab=", AbelianInvariants(P), " exp=", Exponent(P),
        " d=", Length(AbelianInvariants(P)),
        " |P'|=", Size(DerivedSubgroup(P)),
        " time=", Runtime()-t0, "\n");
  if Size(P) > 2^15 or Size(P) < 32 then return; fi;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  pc := Pcgs(Image(phi));
  # N = preimage of <abc Phi>
  N := PreImage(phi, Subgroup(Image(phi), [Image(phi, Image(epi, a*b*c))]));
  Print("  |N|=", Size(N), " N/Phi order ", Index(N, FrattiniSubgroup(P)),
        " Nab=", AbelianInvariants(N), " |N'|=", Size(DerivedSubgroup(N)),
        " classN=", NilpotencyClassOfGroup(N), " dN=", Length(AbelianInvariants(N)),
        " |N/N'|=", Index(N, DerivedSubgroup(N)), "\n");
end;

# Family of sigma-closed relator sets. Words use a,b,c only; Close orbits them.
rels1 := [a^4, Comm(a, b)];
rels2 := [a^8, Comm(a, b)^2, Comm(a, b)*Comm(b, a)]; # redundant
rels3 := [a^4, Comm(Comm(a, b), a), (a*b*c)^2];
rels4 := [a^8, Comm(a, b)^2, Comm(Comm(a, b), c)];
rels5 := [a^4, a^2*b^-2, Comm(a, b)*Comm(a, c)];
rels6 := [a^8, a^2*(b*c)^-1, Comm(a, b)^2];
rels7 := [a^4, Comm(a, b)*a^2, Comm(a, b)*Comm(b, c)*Comm(c, a)];
rels8 := [a^8, Comm(a, b)*a^4, (a*b)^4];
rels9 := [a^16, a^4*b^-4, Comm(a, b)^4, Comm(Comm(a, b), a)^2];
rels10 := [a^8, Comm(a, b)^4, Comm(a, b)*Comm(b, c)^-1];

Probe("r1", rels1, 4);
Probe("r3", rels3, 5);
Probe("r4", rels4, 5);
Probe("r5", rels5, 5);
Probe("r6", rels6, 5);
Probe("r7", rels7, 5);
Probe("r8", rels8, 5);
Probe("r9", rels9, 4);
Probe("r10", rels10, 5);
Print("DONE\n");
QUIT;
