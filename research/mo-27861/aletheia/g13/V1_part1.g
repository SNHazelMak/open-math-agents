SizeScreen([200,100]);;
inp := "V1_src1.txt";; outf := "V1_part1.out";;
PrintTo(outf, "");;
for line in SplitString(StringFile(inp), "\n") do
  if line = "" then continue; fi;
  r := List(SplitString(line, " "), Int);
  n := r[1]; i := r[2]; s := r[3];
  G := SmallGroup(n, i);
  if IsAbelian(G) then AppendTo(outf, n, " ", i, " abelian\n"); continue; fi;
  z := AbelianInvariants(Centre(G)); ab := AbelianInvariants(G);
  ez := Maximum(z); eab := Maximum(ab);
  h := Product(z, x -> Product(ab, y -> Gcd(x, y)));
  k := Log(n, 2); m := Log(s, 2); a := Log(ez, 2);
  if ez = 2 then reason := "elem";
  elif eab mod ez <> 0 then reason := "exp";
  elif h * n < 2 * s then reason := "hom";
  else
    R := QuoInt(m - k + 1 + a - 1, a);
    if Minimum(2*R, 3*(R-1)) + a - 1 > k - 2 then reason := "rank"; else reason := "NEED"; fi;
  fi;
  AppendTo(outf, n, " ", i, " ", reason, "\n");
od;
AppendTo(outf, "# DONE\n");
QUIT;
