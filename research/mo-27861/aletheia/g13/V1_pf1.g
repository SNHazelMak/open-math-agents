SizeScreen([200,100]);;
outf := "V1_pf1.out";; PrintTo(outf, "");;
for line in SplitString(StringFile("V1_pf1.txt"), "\n") do
  if line = "" then continue; fi;
  r := List(SplitString(line, " "), Int); n := r[1];
  G := SmallGroup(n, r[2]); A := AutomorphismGroup(G); s := Size(A);
  if s <> r[3] then AppendTo(outf, "MISMATCH ", r, "\n"); continue; fi;
  P := Image(IsomorphismPcGroup(A)); Zc := Centre(P); c := Size(Zc); e := Exponent(Zc);
  if IsAbelian(P) then tag := "abelian"; val := 0;
  elif e <> Exponent(Centre(G)) then tag := "exp"; val := 0;
  elif c * n < 2 * s then tag := "outer"; val := 0;
  else
    Q := P / Zc;
    val := Size(Q) * Product(AbelianInvariants(Q), x -> Product(AbelianInvariants(Zc), y -> Gcd(x, y))) / Size(Centre(Q));
    if n mod val <> 0 then tag := "I";
    else tag := "aut"; val := Size(AutomorphismGroup(P)); fi;
  fi;
  AppendTo(outf, n, " ", r[2], " ", s, " ", c, " ", e, " ", tag, " ", val, "\n");
od;
AppendTo(outf, "# DONE\n");
QUIT;


