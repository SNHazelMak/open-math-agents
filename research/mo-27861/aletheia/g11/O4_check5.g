# O4_check5.g -- stage 4: for the stage-3 survivors (rows "n i s c true" in
# O4_check4_p*.out) decide whether G could be in a 2-cycle at all:
#   (G) Gaschuetz: if G is a p-group and c = |Z(Aut G)| is a power of p, then Aut G is a
#       p-group (O1) and |Aut(Aut G)| = n forces c >= p s / n;
#   (F) O1 (g10/O1_rev.md): |G/F(G)| = |Aut G/F(Aut G)| and, for every prime l,
#       |O_l(Aut G)| |Z(G)|_l = |O_l(G)| |Out G|_l;
#   (A) |Aut(Aut G)| = n  (necessary for Aut^2 G = G).
# Output rows "n i s c gasch (|Aut(Aut G)| or O1-fails) cycle?"; last column must be false.
# Usage: set PART, NPARTS, OUTFILE (and optionally FILES), then Read this file.
rows := [];
if not IsBound(FILES) then
  FILES := ["O4_check4_p0.out", "O4_check4_p1.out", "O4_check4_p2.out", "O4_check4_p3.out"];
fi;
for f in FILES do
  if IsExistingFile(f) then
    for l in SplitString(StringFile(f), "\n") do
      if l <> "" and l[1] <> '#' then
        l := SplitString(l, " ");
        if l[5] = "true" then Add(rows, List(l{[1 .. 4]}, Int)); fi;
      fi;
    od;
  fi;
od;
Sort(rows);
PrintTo(OUTFILE, "");
k := 0;; cnt := [0, 0, 0];;
for r in rows do
  k := k + 1;
  if k mod NPARTS <> PART then continue; fi;
  n := r[1];; i := r[2];; s := r[3];; c := r[4];;
  G := SmallGroup(n, i);
  cnt[1] := cnt[1] + 1;
  gasch := true;
  if IsPGroup(G) and IsPGroup(Centre(G)) and c > 1
     and Set(Factors(c)) = [PrimePGroup(G)] then
    # then Aut G is nilpotent (O1: G/F(G) is invariant) with p-group centre, so a p-group
    gasch := c * n >= PrimePGroup(G) * s;
  fi;
  if not gasch then
    AppendTo(OUTFILE, n, " ", i, " ", s, " ", c, " false - false\n");
    continue;
  fi;
  cnt[2] := cnt[2] + 1;
  A := AutomorphismGroup(G);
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
    AppendTo(OUTFILE, n, " ", i, " ", s, " ", c, " true O1-fails false\n");
    continue;
  fi;
  aa := Size(AutomorphismGroup(P));
  if aa = n then cnt[3] := cnt[3] + 1; fi;
  AppendTo(OUTFILE, n, " ", i, " ", s, " ", c, " true ", aa, " ", aa = n, "\n");
od;
AppendTo(OUTFILE, "# part ", PART, " rows ", cnt[1], " gaschuetz-ok ", cnt[2],
         " |Aut Aut G| = n ", cnt[3], " DONE\n");
QUIT;
