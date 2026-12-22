# O3_ver2: re-verify census |Aut G| on a random sample of 400 non-cyclic groups with centre (seed 27861).
out := "O3_ver2_sample.out";;
PrintTo(out, "GAP ", GAPInfo.Version, "\n");
stream := InputTextFile("O3_ver2_sample.txt");; bad := 0;; k := 0;;
line := ReadLine(stream);;
while line <> fail do
  row := List(SplitString(NormalizedWhitespace(line), " "), Int);
  k := k + 1;
  if Size(AutomorphismGroup(SmallGroup(row[1], row[2]))) <> row[3] then bad := bad + 1; AppendTo(out, "MISMATCH ", row, "\n"); fi;
  line := ReadLine(stream);
od;
AppendTo(out, "checked=", k, " mismatches=", bad, "\nDONE\n");
QUIT;
