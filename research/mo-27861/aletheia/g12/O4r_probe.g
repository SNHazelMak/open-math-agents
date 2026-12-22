SizeScreen([200, 100]);;
LoadPackage("autpgrp");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
ids := [64, 67, 70, 73, 76, 79, 82, 99, 114];
for i in ids do
  t0 := Runtime();
  G := SmallGroup(256, i);
  A := AutomorphismGroup(G);
  ZA := Centre(A);
  t1 := Runtime();
  P := Image(IsomorphismPcGroup(A));
  zp := Centre(P);
  qq := P / ClosureGroup(DerivedSubgroup(P), zp);
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := Size(A) * hh / Size(z2);
  t2 := Runtime();
  Print(i, " c=", Size(ZA), " Zinv=", AbelianInvariants(ZA),
        " ZG=", AbelianInvariants(Centre(G)),
        " ia=", ia, " div=", IsInt(ia) and 256 mod ia = 0,
        " aut_ms=", t1 - t0, " I_ms=", t2 - t1, "\n");
od;
Print("PROBE DONE\n");
QUIT;
