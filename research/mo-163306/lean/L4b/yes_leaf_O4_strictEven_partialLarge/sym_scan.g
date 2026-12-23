# Among order-3 symmetries, compare commutator orders of the Klein action and the C4 action.
SizeScreen([2000, 16]);;

Moved := function(V, autos)
  local sub, a, v;
  sub := TrivialSubgroup(V);
  for a in autos do
    for v in GeneratorsOfGroup(V) do
      sub := ClosureGroup(sub, v ^ -1 * Image(a, v));
    od;
  od;
  return sub;
end;

SymScan := function(ords)
  local V, A, elts, ord3, invs, n, eq, both, sigma, alpha, beta, tau, MV, NV, rM, rN, i;
  V := AbelianGroup(IsPcGroup, ords);
  A := AutomorphismGroup(V);
  elts := AsList(A);
  ord3 := Filtered(elts, g -> Order(g) = 3);
  invs := Filtered(elts, g -> Order(g) = 2);
  Print("# ", ords, " ord3 ", Length(ord3), " inv ", Length(invs), "\n");
  n := 0; eq := 0; both := 0;
  for sigma in ord3 do
    for alpha in invs do
      beta := sigma * alpha * sigma ^ -1;
      if Order(beta) <> 2 or alpha * beta <> beta * alpha then continue; fi;
      if alpha = beta or IsOne(alpha * beta) then continue; fi;
      if sigma * beta * sigma ^ -1 <> alpha * beta and sigma * beta * sigma ^ -1 <> beta * alpha then
        continue;
      fi;
      for tau in elts do
        if not (Order(tau) in [2, 4]) then continue; fi;
        if sigma * tau * sigma ^ -1 <> tau then continue; fi;
        if alpha * tau <> tau * alpha or beta * tau <> tau * beta then continue; fi;
        n := n + 1;
        MV := Moved(V, [alpha, beta]);
        NV := Moved(V, [tau]);
        if Size(MV) = Size(NV) and Size(MV) > 1 then
          eq := eq + 1;
          rM := Length(AbelianInvariants(V / MV));
          rN := Length(AbelianInvariants(V / NV));
          if rM + 2 = rN + 1 then
            both := both + 1;
            if both <= 8 then
              Print("BOTH ", ords, " |M'|=", Size(MV), " rM=", rM, " rN=", rN,
                    " ordTau=", Order(tau), " |V|=", Size(V), "\n");
            fi;
          elif eq <= 5 then
            Print("eqDerived not rank ", ords, " |'|=", Size(MV), " r ", rM, rN, "\n");
          fi;
        fi;
      od;
    od;
  od;
  Print("# ", ords, " sym triples ", n, " equal derived ", eq, " also rank ", both, "\n");
end;

Print("SYM start\n");
SymScan([4, 4]);
SymScan([4, 4, 2]);
SymScan([4, 2, 2, 2]);
Print("SYM done\n");
QUIT;
