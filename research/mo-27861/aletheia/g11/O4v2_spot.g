# Recompute stage-4 reasons for a sample not identical to O4v_spot2.g.
# Recorded lines are comments only; the script recomputes from SmallGroup.
OUT := "O4v2_spot.out";;
PrintTo(OUT, "");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
# n, i, recorded s, recorded c, recorded reason
sample := [
  [64, 95, 1024, 16, "G"],
  [64, 112, 512, 8, "G"],
  [144, 55, 576, 4, "O1"],
  [160, 12, 640, 8, "O1"],
  [64, 75, 1024, 32, "I"],
  [128, 129, 512, 16, "I"],
  [320, 179, 640, 8, "A"],
  [320, 215, 640, 8, "A"],
  [8, 3, 8, 2, "D8"]
];;
# The last two are sanity: (48,48) is a known fixed point; (16,14) is C2^4, |Aut|=20160.
Decide := function(n, i, sRec, cRec)
  local G, A, s, c, gasch, P, fitok, o, l, zp, gen, qq, hh, nat, z2, ia, reason;
  G := SmallGroup(n, i);
  A := AutomorphismGroup(G);
  s := Size(A);
  c := Size(Centre(A));
  gasch := true;
  if IsPGroup(G) and c > 1 and Set(Factors(c)) = [PrimePGroup(G)] then
    gasch := c * n >= PrimePGroup(G) * s;
  fi;
  if not gasch then
    return [s, c, "G", 0];
  fi;
  if IsSolvableGroup(A) then
    P := Image(IsomorphismPcGroup(A));
  else
    P := Image(IsomorphismPermGroup(A));
  fi;
  fitok := Size(G) / Size(FittingSubgroup(G)) = Size(P) / Size(FittingSubgroup(P));
  o := s * Size(Centre(G)) / n;
  for l in Set(Factors(n * s)) do
    if fitok and Size(PCore(P, l)) * l^PValuation(Size(Centre(G)), l)
         <> Size(PCore(G, l)) * l^PValuation(o, l) then
      fitok := false;
    fi;
  od;
  if not fitok then
    return [s, c, "O1", 0];
  fi;
  zp := Centre(P);
  gen := Subgroup(P, Concatenation(GeneratorsOfGroup(DerivedSubgroup(P)), GeneratorsOfGroup(zp)));
  qq := P / gen;
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := s * hh / Size(z2);
  if not (IsInt(ia) and n mod ia = 0) then
    return [s, c, "I", ia];
  fi;
  return [s, c, "A", Size(AutomorphismGroup(P))];
end;
for row in sample do
  ans := Decide(row[1], row[2], row[3], row[4]);
  AppendTo(OUT, row[1], " ", row[2], " expect ", row[5],
           " got ", ans[3], " s ", ans[1], "=", row[3],
           " c ", ans[2], "=", row[4], " extra ", ans[4], "\n");
od;
# census |Aut| vs recomputation for every stage-3 survivor of order <= 96
# (stage-3 file rows "n i s c survive")
bad := [];; nChk := 0;;
for f in ["O4_check4_p0.out", "O4_check4_p1.out", "O4_check4_p2.out", "O4_check4_p3.out"] do
  for l in SplitString(StringFile(f), "\n") do
    if l = "" or l[1] = '#' then continue; fi;
    w := SplitString(l, " ");
    n := Int(w[1]);;
    if n > 96 then continue; fi;
    i := Int(w[2]);; s := Int(w[3]);; c := Int(w[4]);;
    G := SmallGroup(n, i);
    A := AutomorphismGroup(G);
    nChk := nChk + 1;
    if Size(A) <> s or Size(Centre(A)) <> c then
      Add(bad, [n, i, s, Size(A), c, Size(Centre(A))]);
    fi;
  od;
od;
AppendTo(OUT, "stage3 order<=96 checked ", nChk, " |Aut| or |ZAut| mismatches ", bad, "\n");
G := SmallGroup(16, 14);
AppendTo(OUT, "C2^4 |Aut| ", Size(AutomorphismGroup(G)), " |ZAut| ", Size(Centre(AutomorphismGroup(G))), "\n");
AppendTo(OUT, "DONE\n");
QUIT;
