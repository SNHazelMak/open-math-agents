SizeScreen([200, 100]);;
LoadPackage("autpgrp");
HomOrd := function(a, b)
  local x, y, r; r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
ids := [8265, 16703, 15659, 46413, 64];
for i in ids do
  G := SmallGroup(256, i);
  t0 := Runtime();
  A := AutomorphismGroup(G);
  t1 := Runtime();
  Print(i, " abelian=", IsAbelian(A), " s=", Size(A), " c=", Size(Centre(A)),
        " aut_ms=", t1 - t0);
  if IsAbelian(A) then
    inv := AbelianInvariants(A);
    t2 := Runtime();
    aa := Size(AutomorphismGroup(A));
    t3 := Runtime();
    Print(" inv=", inv, " inv_ms=", t2 - t1, " |AutA|=", aa, " aa_ms=", t3 - t2, "\n");
  else
    P := Image(IsomorphismPcGroup(A));
    t2 := Runtime();
    zp := Centre(P);
    qq := P / ClosureGroup(DerivedSubgroup(P), zp);
    hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
    nat := NaturalHomomorphismByNormalSubgroup(P, zp);
    z2 := PreImage(nat, Centre(Image(nat)));
    ia := Size(A) * hh / Size(z2);
    t3 := Runtime();
    Print(" pc_ms=", t2 - t1, " I_ms=", t3 - t2, " ia=", ia, " div=", IsInt(ia) and 256 mod ia = 0, "\n");
  fi;
  Unbind(A); Unbind(G);
od;
Print("TIME2 DONE\n");
QUIT;