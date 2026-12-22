SizeScreen([200, 100]);;
Print("GAP ", GAPInfo.Version, " bench2\n");
LoadPackage("autpgrp");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
ids := [64, 532, 6631, 8265, 15659, 32273, 39342, 46413, 56052, 5, 40, 99];
for i in ids do
  t0 := Runtime();
  G := SmallGroup(256, i);
  A := AutomorphismGroupPGroup(G);
  t1 := Runtime();
  P := PcGroupAutPGroup(A);
  t2 := Runtime();
  ZA := Centre(P);
  c := Size(ZA);
  t3 := Runtime();
  zp := ZA;
  qq := P / ClosureGroup(DerivedSubgroup(P), zp);
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := Size(P) * hh / Size(z2);
  t4 := Runtime();
  Print(i, " s=", Size(P), " c=", c,
        " invZ=", AbelianInvariants(ZA),
        " ia=", ia, " div=", IsInt(ia) and 256 mod ia = 0,
        " ag=", t1 - t0, " pc=", t2 - t1, " cent=", t3 - t2, " I=", t4 - t3, "\n");
  Unbind(P); Unbind(A); Unbind(G);
od;
Print("BENCH2 DONE\n");
QUIT;
