# Second pass on SURV rows. Set PART, NPARTS, ORDER, INFILE, OUTFILE, RESUME.
# INFILE lines: "i s c SURV" (or any tag; only SURV is processed).
# Uses the autpgrp pc presentation. Test (I), then (F), then |Aut Aut|.
SizeScreen([200, 100]);;
if not IsBound(RESUME) then RESUME := false; fi;
Print("GAP ", GAPInfo.Version, " second part ", PART, " order ", ORDER, "\n");
LoadPackage("autpgrp");

HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;

# Abelian 2-groups with |Aut| = 2^8 are exactly C_512, C_2 x C_128, C_4 x C_16
# (Hillar-Rhea, proved in O4r_gen.md). None closes a nonconstant 2-cycle
# with a member of order 256; the explicit check is O4r_abelian.g.
AbelExcluded := function(P, n)
  local s, inv;
  if not IsAbelian(P) then return false; fi;
  s := Size(P);
  if s <> 64 and s <> 256 and s <> 512 then return true; fi;
  inv := AbelianInvariants(P);
  if inv = [512] or inv = [2, 128] or inv = [4, 16] then return true; fi;
  return false;
end;

Decide := function(G, i)
  local A, P, s, zp, qq, hh, nat, z2, ia, n, fitok, o, l, AA, Q, iso;
  n := Size(G);
  A := AutomorphismGroupPGroup(G);
  P := PcGroupAutPGroup(A);
  s := Size(P);
  if IsAbelian(P) then
    if AbelExcluded(P, n) then return [s, "abel"]; fi;
    return [s, "abel-unexpected"];
  fi;
  zp := Centre(P);
  qq := P / ClosureGroup(DerivedSubgroup(P), zp);
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := s * hh / Size(z2);
  if not (IsInt(ia) and n mod ia = 0) then return [s, "I"]; fi;
  fitok := Size(G) / Size(FittingSubgroup(G)) = Size(P) / Size(FittingSubgroup(P));
  o := s * Size(Centre(G)) / n;
  for l in Filtered(Set(Factors(n * s)), x -> x > 1) do
    if fitok and Size(PCore(P, l)) * l ^ PValuation(Size(Centre(G)), l)
         <> Size(PCore(G, l)) * l ^ PValuation(o, l) then
      fitok := false;
    fi;
  od;
  if not fitok then return [s, "F"]; fi;
  if s > 8192 then return [s, Concatenation("Ipass:", String(ia))]; fi;
  AA := AutomorphismGroup(P);
  if Size(AA) <> n then return [s, Concatenation("aut:", String(Size(AA)))]; fi;
  if IsSolvableGroup(AA) then
    Q := Image(IsomorphismPcGroup(AA));
  else
    Q := Image(IsomorphismPermGroup(AA));
  fi;
  iso := IsomorphismGroups(Q, G);
  if iso = fail then return [s, "notiso"]; fi;
  return [s, "HIT"];
end;

rows := [];
for l in SplitString(StringFile(INFILE), "\n") do
  if l <> "" and not (l[1] = '#') then Add(rows, SplitString(l, " ")); fi;
od;
done := [];
if RESUME and IsExistingFile(OUTFILE) then
  for l in SplitString(StringFile(OUTFILE), "\n") do
    if l <> "" and l[1] <> '#' then
      Add(done, Int(SplitString(l, " ")[1]));
    fi;
  od;
  Print("resume ", Length(done), " rows\n");
else
  PrintTo(OUTFILE, "");
fi;

k := 0;; nchk := 0;; nhit := 0;; nerr := 0;;
for r in rows do
  k := k + 1;
  if k mod NPARTS <> PART then continue; fi;
  if Length(r) < 4 or r[4] <> "SURV" then continue; fi;
  i := Int(r[1]);
  if i in done then continue; fi;
  nchk := nchk + 1;
  G := SmallGroup(ORDER, i);
  res := CALL_WITH_CATCH(Decide, [G, i]);
  if res[1] = true then
    if res[2][2] = "HIT" then nhit := nhit + 1; fi;
    AppendTo(OUTFILE, i, " ", res[2][1], " ", res[2][2], "\n");
    Print("second ", i, " ", res[2][2], "\n");
  else
    nerr := nerr + 1;
    AppendTo(OUTFILE, i, " ERROR\n");
    Print("ERROR ", i, "\n");
  fi;
  Unbind(G);
  if nchk mod 50 = 0 then GASMAN("collect"); fi;
od;
AppendTo(OUTFILE, "# second part ", PART, " checked ", nchk, " hit ", nhit,
         " err ", nerr, " DONE\n");
Print("second part ", PART, " checked ", nchk, " hit ", nhit, " err ", nerr, " DONE\n");
QUIT;
