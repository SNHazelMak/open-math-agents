# O4r residual filter. Set PART, NPARTS, ORDER, INFILE, OUTFILE before Read.
# Optional: RESUME, LIMIT.
# A stage-2 row lies on a nonconstant O4 type-(2) or type-(3) 2-cycle only if
# the computed A = Aut(G) satisfies Theorem A, (F1), (F2), (G), (F) and (I)
# of O4_rev.md, and |Aut(A)| = |G| with Aut(A) isomorphic to G.
# Output rows: "i s c tag".
SizeScreen([200, 100]);;
if not IsBound(RESUME) then RESUME := false; fi;
Print("GAP ", GAPInfo.Version, " part ", PART, " order ", ORDER, "\n");
LoadPackage("autpgrp");

HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;

PiPart := function(m, ps)
  local r, p;
  r := 1;
  for p in ps do
    while IsInt(m) and m mod p = 0 do
      m := m / p;
      r := r * p;
    od;
  od;
  return r;
end;

PiNumber := function(m, ps)
  return IsPosInt(m) and PiPart(m, ps) = m;
end;

PrimesOf := function(m)
  if not IsPosInt(m) or m = 1 then return []; fi;
  return Filtered(Set(Factors(m)), x -> x > 1);
end;

# Theorem A(2), A(3) plus (F1), (F2), (G). True only if some role survives.
Admissible := function(G, ZA, s)
  local ZG, z, pz, c, pc, h, p, ps, o, oL, m, asK, asL, n, q;
  n := Size(G);
  ZG := Centre(G);
  z := Size(ZG);
  pz := PrimesOf(z);
  c := Size(ZA);
  pc := PrimesOf(c);
  h := HomOrd(AbelianInvariants(G / DerivedSubgroup(G)), AbelianInvariants(ZG));
  if Length(pz) = 1 then
    p := pz[1];
    o := s * z / n;
    oL := n * c / s;
    m := 1;
    if IsNilpotentGroup(G) then m := p; fi;
    if c > 1 and PiNumber(c, [p]) and PiNumber(o, [p]) and PiNumber(oL, [p])
       and n / PiPart(n, [p]) = s / PiPart(s, [p])
       and c <= h and c * n >= s * m then
      asK := IsCyclic(ZG) or z = p * p;
      asL := IsCyclic(ZA) or c = p * p;
      if asK or asL then return true; fi;
    fi;
  fi;
  if Length(pz) = 2 and z = pz[1] * pz[2] then
    ps := pz;
    q := pz[2];
    o := s * z / n;
    oL := n * c / s;
    if c > 1 and PiNumber(c, ps) and c mod q = 0 and PiNumber(o, ps) and PiNumber(oL, ps)
       and n / PiPart(n, ps) = s / PiPart(s, ps)
       and c <= h and c * n >= s then
      return true;
    fi;
  fi;
  if Length(pc) = 2 and c = pc[1] * pc[2] and IsCyclic(ZA) then
    ps := pc;
    q := pc[2];
    o := s * z / n;
    oL := n * c / s;
    if z mod q = 0 and IsSubset(ps, pz) and PiNumber(o, ps) and PiNumber(oL, ps)
       and n / PiPart(n, ps) = s / PiPart(s, ps)
       and c <= h and c * n >= s then
      return true;
    fi;
  fi;
  return false;
end;

# (I), then (F), then |Aut(A)| = |G| and isomorphism. A is already known to be admissible.
Second := function(G, A, s)
  local P, zp, qq, hh, nat, z2, ia, n, o, l, fitok, AA, Q, iso;
  n := Size(G);
  if IsSolvableGroup(A) then
    P := Image(IsomorphismPcGroup(A));
  else
    P := Image(IsomorphismPermGroup(A));
  fi;
  zp := Centre(P);
  qq := P / ClosureGroup(DerivedSubgroup(P), zp);
  hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
  nat := NaturalHomomorphismByNormalSubgroup(P, zp);
  z2 := PreImage(nat, Centre(Image(nat)));
  ia := s * hh / Size(z2);
  if not (IsInt(ia) and n mod ia = 0) then return "I"; fi;
  fitok := Size(G) / Size(FittingSubgroup(G)) = Size(P) / Size(FittingSubgroup(P));
  o := s * Size(Centre(G)) / n;
  for l in PrimesOf(n * s) do
    if fitok and Size(PCore(P, l)) * l ^ PValuation(Size(Centre(G)), l)
         <> Size(PCore(G, l)) * l ^ PValuation(o, l) then
      fitok := false;
    fi;
  od;
  if not fitok then return "F"; fi;
  AA := AutomorphismGroup(P);
  if Size(AA) <> n then return Concatenation("aut:", String(Size(AA))); fi;
  if IsSolvableGroup(AA) then
    Q := Image(IsomorphismPcGroup(AA));
  else
    Q := Image(IsomorphismPermGroup(AA));
  fi;
  iso := IsomorphismGroups(Q, G);
  if iso = fail then return "notiso"; fi;
  return "HIT";
end;

rows := [];
for l in SplitString(StringFile(INFILE), "\n") do
  if l <> "" then Add(rows, SplitString(l, " ")); fi;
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

k := 0;; nchk := 0;; nsecond := 0;; nhit := 0;; nerr := 0;; nmismatch := 0;;
for r in rows do
  k := k + 1;
  if k mod NPARTS <> PART then continue; fi;
  i := Int(r[1]);;
  if i in done then continue; fi;
  s0 := Int(r[2]);;
  nchk := nchk + 1;
  if IsBound(LIMIT) and nchk > LIMIT then break; fi;
  G := SmallGroup(ORDER, i);
  A := AutomorphismGroup(G);
  s := Size(A);
  if s <> s0 then nmismatch := nmismatch + 1; fi;
  ZA := Centre(A);
  c := Size(ZA);
  if s <= 511 then
    AppendTo(OUTFILE, i, " ", s, " ", c, " census\n");
  elif not Admissible(G, ZA, s) then
    AppendTo(OUTFILE, i, " ", s, " ", c, " no\n");
  elif IsBound(DOSECOND) and DOSECOND then
    nsecond := nsecond + 1;
    Print("second ", i, " s=", s, " c=", c, "\n");
    res := CALL_WITH_CATCH(Second, [G, A, s]);
    if res[1] = true then
      if res[2] = "HIT" then nhit := nhit + 1; fi;
      AppendTo(OUTFILE, i, " ", s, " ", c, " ", res[2], "\n");
    else
      nerr := nerr + 1;
      AppendTo(OUTFILE, i, " ", s, " ", c, " ERROR\n");
      Print("ERROR ", i, "\n");
    fi;
  else
    nsecond := nsecond + 1;
    AppendTo(OUTFILE, i, " ", s, " ", c, " SURV\n");
  fi;
  Unbind(A);
  Unbind(ZA);
  Unbind(G);
  if nchk mod 200 = 0 then
    GASMAN("collect");
    Print("part ", PART, " checked ", nchk, " second ", nsecond, " hit ", nhit, "\n");
  fi;
od;
AppendTo(OUTFILE, "# part ", PART, " checked ", nchk, " second ", nsecond,
         " hit ", nhit, " err ", nerr, " mismatch ", nmismatch, " DONE\n");
Print("part ", PART, " checked ", nchk, " second ", nsecond, " hit ", nhit,
      " err ", nerr, " mismatch ", nmismatch, " DONE\n");
QUIT;