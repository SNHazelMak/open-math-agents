SizeScreen([200,100]);;
L := EvalString(Concatenation("[", StringFile("V1_brute_list.txt"), "]"));;
outf := "V1_brute.out";; PrintTo(outf, "");;
for r in L do
  G := SmallGroup(r[1], r[2]);
  A := AutomorphismGroup(G);
  if Size(A) <> r[3] then AppendTo(outf, "MISMATCH ", r, "\n"); fi;
  P := Image(IsomorphismPcGroup(A));
  AA := AutomorphismGroup(P);
  t := Size(AA);
  res := "no";
  if t = r[1] then
    if IdGroup(Image(IsomorphismPcGroup(AA))) = [r[1], r[2]] then res := "CYCLE"; fi;
  fi;
  AppendTo(outf, r[1], " ", r[2], " ", r[3], " ", t, " ", res, "\n");
od;
AppendTo(outf, "# DONE\n");
QUIT;
