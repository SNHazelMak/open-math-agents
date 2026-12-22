# Spot-check stage-4 reasons and stage-3 role flags. Does not overwrite O4_check*.out.
OUT := "O4v_spot.out";;
PrintTo(OUT, "");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
PIn := function(m, ps)
  return IsPosInt(m) and IsSubset(ps, Filtered(Set(Factors(m)), x -> x > 1));
end;
Decide := function(n, i)
  local G, A, s, c, gasch, P, fit, o, l, zp, qq, hh, nat, z2, ia, aa, why;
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
  fit := Size(G) / Size(FittingSubgroup(G)) = Size(P) / Size(FittingSubgroup(P));
  o := s * Size(Centre(G)) / n;
  for l in Set(Factors(n * s)) do
    if not fit then break; fi;
    if Size(PCore(P, l)) * l ^ PValuation(Size(Centre(G)), l)
         <> Size(PCore(G, l)) * l ^ PValuation(o, l) then
      fit := false;
    fi;
  od;
  if not fit then
    return [s, c, "O1", 0];
  fi;
  zp := Centre(P);
  qq := P / ClosureGroup(DerivedSubgroup(P), zp);
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := s * hh / Size(z2);
  if not (IsInt(ia) and n mod ia = 0) then
    return [s, c, "I", ia];
  fi;
  if IsAbelian(P) then
    aa := Size(AutomorphismGroup(AbelianGroup(AbelianInvariants(P))));
  elif Size(P) <= 256 then
    aa := Size(AutomorphismGroup(P));
  else
    aa := -2;
  fi;
  if aa = n then
    why := "HIT";
  elif aa = -2 then
    why := "A?";
  else
    why := "A";
  fi;
  return [s, c, why, aa];
end;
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
];
for row in samples do
  d := Decide(row[1], row[2]);
  AppendTo(OUT, row[1], " ", row[2], " expect ", row[5], " got ", d[3],
           " s ", d[1], "=", row[3], " c ", d[2], "=", row[4], " extra ", d[4], "\n");
od;
stage2 := [];
for line in SplitString(StringFile("O4_stage2.txt"), "\n") do
  if line <> "" then
    line := SplitString(line, " ");
    if Int(line[1]) <= 96 then
      Add(stage2, [Int(line[1]), Int(line[2]), Int(line[3])]);
    fi;
  fi;
od;
recorded := [];
for fn in ["O4_check4_p0.out", "O4_check4_p1.out", "O4_check4_p2.out", "O4_check4_p3.out"] do
  for line in SplitString(StringFile(fn), "\n") do
    if line <> "" and line[1] <> '#' then
      line := SplitString(line, " ");
      if Int(line[1]) <= 96 then
        Add(recorded, [Int(line[1]), Int(line[2]), line[5]]);
      fi;
    fi;
  od;
od;
mismatch := [];;
n3 := 0;;
for row in stage2 do
  n3 := n3 + 1;
  G := SmallGroup(row[1], row[2]);
  ZG := Centre(G);
  pz := Set(Factors(Size(ZG)));
  ZA := Centre(AutomorphismGroup(G));
  c := Size(ZA);
  pc := Filtered(Set(Factors(c)), x -> x > 1);
  oL := row[1] * c / row[3];
  ok := false;
  if Length(pz) = 1 then
    p := pz[1];
    if PIn(c, [p]) and c > 1 and PIn(oL, [p]) then ok := true; fi;
    if PIn(c, [p]) and c > 1 and (IsCyclic(ZA) or c = p ^ 2) and PIn(oL, [p]) then ok := true; fi;
  fi;
  if Length(pz) = 2 and Size(ZG) = pz[1] * pz[2] then
    if c > 1 and PIn(c, pz) and c mod pz[2] = 0 and PIn(oL, pz) then ok := true; fi;
  fi;
  if Length(pc) = 2 and c = pc[1] * pc[2] and Size(ZG) mod pc[2] = 0
     and IsSubset(pc, pz) and PIn(oL, pc) then ok := true; fi;
  got := "false";;
  if ok then got := "true"; fi;
  pos := Position(List(recorded, x -> [x[1], x[2]]), [row[1], row[2]]);
  if pos = fail or recorded[pos][3] <> got then
    Add(mismatch, [row[1], row[2], got, pos]);
  fi;
od;
AppendTo(OUT, "stage3 recheck order<=96 ", n3, " mismatches ", mismatch, "\n");
for t in [[8, 3], [16, 8], [27, 3]] do
  G := SmallGroup(t[1], t[2]);
  AppendTo(OUT, "id ", t[1], " ", t[2], " |Aut| ", Size(AutomorphismGroup(G)), "\n");
od;
for p in [2, 3, 5, 7, 11] do
  AppendTo(OUT, "ZGL ", p, " ", Size(Centre(GL(2, p))), "\n");
od;
AppendTo(OUT, "DONE\n");
QUIT;
