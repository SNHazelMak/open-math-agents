# O3_ver2 verbatim rerun of O3_rev_check.g (output renamed). Run from the directory containing O3_rev_gap.txt. No partner-centre prefilter.
out := "O3_ver2_rerun.out";;
PrintTo(out, "GAP ", GAPInfo.Version, "\n");
stream := InputTextFile("O3_rev_gap.txt");;
counts := [0, 0, 0, 0, 0, 0];;
CheckRow := function(row)
  local n, i, s, p, flag, G, z, A, P, za, rk, b;
  n := row[1]; i := row[2]; s := row[3]; p := row[4]; flag := row[5];
  if n > 511 or s <= 511 or s <> n*p or not IsPrimeInt(p) then Error(row); fi;
  counts[1] := counts[1]+1;
  G := SmallGroup(n, i);
  z := Centre(G);
  if Size(z) <> p then return; fi;
  counts[2] := counts[2]+1;
  A := AutomorphismGroup(G);
  if Size(A) <> s then Error("census order mismatch ", row); fi;
  if IsSolvableGroup(A) then
    P := Image(IsomorphismPcGroup(A));
  else
    P := Image(IsomorphismPermGroup(A));
  fi;
  za := Size(Centre(P));
  if flag = 0 then
    if za <> 1 then Error("census centre mismatch ", row); fi;
    counts[3] := counts[3]+1;
  fi;
  rk := Number(AbelianInvariants(G), x -> x mod p = 0);
  if za = p then
    counts[4] := counts[4]+1;
    if rk = 1 then counts[5] := counts[5]+1; fi;
  fi;
  b := Size(AutomorphismGroup(P));
  if b = n then counts[6] := counts[6]+1; fi;
  AppendTo(out, n, " ", i, " p=", p, " flag=", flag, " |ZAut|=", za,
           " rank=", rk, " |Aut2|=", b, "\n");
end;;
line := ReadLine(stream);;
while line <> fail do
  CheckRow(List(SplitString(NormalizedWhitespace(line), " "), Int));
  line := ReadLine(stream);
od;
CloseStream(stream);
AppendTo(out, "gap=", counts[1], " primeZ=", counts[2], " primeZ_flag0=", counts[3],
         " partnerZ=", counts[4], " both=", counts[5], " orderReturns=", counts[6], "\n");
for pair in [[336,210], [2,1], [8,4], [384,569]] do
  G := SmallGroup(pair[1], pair[2]);
  A := AutomorphismGroup(G);
  z := Centre(G);
  inn := Size(InnerAutomorphismsAutomorphismGroup(A));
  AppendTo(out, pair, " |Z|=", Size(z), " |Aut|=", Size(A), " |ZAut|=", Size(Centre(A)),
           " |Inn|=", inn, " |Out|=", Size(A)/inn, "\n");
od;
maps := GQuotients(G, CyclicGroup(2));;
AppendTo(out, "384,569 kernels=", Length(maps), " Z<=N=", IsSubset(Kernel(maps[1]), z),
         " |Z2/Z|=", Size(Centre(FactorGroup(G, z))), "\nDONE\n");
QUIT;

