# Spot-check stage-4 discard reasons and a few census orders. Independent of O4_check6.g.
OUT := "O4v_spot.out";;
PrintTo(OUT, "");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
# rows: n i s c expected-reason
samples := [
  [128, 939, 2048, 16, "G"],
  [128, 406, 2048, 16, "G"],
  [64, 21, 512, 8, "G"],
  [480, 607, 7680, 64, "O1"],
  [320, 439, 5120, 64, "O1"],
  [480, 296, 1920, 4, "O1"],
  [192, 1193, 3072, 16, "I"],
  [288, 386, 576, 4, "I"],
  [128, 245, 1024, 16, "I"],
  [64, 69, 512, 512, "A"]
];;
for rec in samples do
  n := rec[1];; i := rec[2];; s0 := rec[3];; c0 := rec[4];;
  G := SmallGroup(n, i);
  A := AutomorphismGroup(G);
  s := Size(A);
  c := Size(Centre(A));
  gasch := true;
  if IsPGroup(G) and c > 1 and Set(Factors(c)) = [PrimePGroup(G)] then
    gasch := c * n >= PrimePGroup(G) * s;
  fi;
  if IsSolvableGroup(A) then
    P := Image(IsomorphismPcGroup(A));
  else
    P := Image(IsomorphismPermGroup(A));
  fi;
  fit := Size(G) / Size(FittingSubgroup(G)) = Size(P) / Size(FittingSubgroup(P));
  o := s * Size(Centre(G)) / n;
  for l in Set(Factors(n * s)) do
    if not fit then break; fi;
    if Size(PCore(P, l)) * l^PValuation(Size(Centre(G)), l)
         <> Size(PCore(G, l)) * l^PValuation(o, l) then
      fit := false;
    fi;
  od;
  zp := Centre(P);
  qq := P / ClosureGroup(DerivedSubgroup(P), zp);
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := s * hh / Size(z2);
  iok := IsInt(ia) and IsInt(n / ia);
  reason := "none";
  aa := -1;
  if not gasch then
    reason := "G";
  elif not fit then
    reason := "O1";
  elif not iok then
    reason := "I";
  else
    if IsAbelian(P) then
      aa := Size(AutomorphismGroup(AbelianGroup(AbelianInvariants(P))));
    elif Size(P) <= 256 then
      aa := Size(AutomorphismGroup(P));
    else
      aa := -2;
    fi;
    if aa = n then reason := "HIT"; elif aa = -2 then reason := "A?"; else reason := "A"; fi;
  fi;
  AppendTo(OUT, n, " ", i, " expect ", rec[5], " got ", reason,
           " s ", s, "=", s0, " c ", c, "=", c0,
           " gasch ", gasch, " fit ", fit, " ia ", ia, " aa ", aa, "\n");
od;
# census spot check
cens := [[32, 22, 512], [64, 69, 512], [96, 204, 0]];
# third filled below from file if needed
for t in [[8, 3], [12, 4], [16, 8], [27, 3], [48, 48]] do
  G := SmallGroup(t[1], t[2]);
  AppendTo(OUT, "id ", t[1], " ", t[2], " |Aut| ", Size(AutomorphismGroup(G)),
           " |Z| ", Size(Centre(G)), " |ZAut| ", Size(Centre(AutomorphismGroup(G))), "\n");
od;
# GL centre
for p in [2, 3, 5, 7, 11] do
  AppendTo(OUT, "Z(GL(2,", p, ")) ", Size(Centre(GL(2, p))), " expect ", p - 1, "\n");
od;
AppendTo(OUT, "DONE\n");
QUIT;
