# Count split extensions V rtimes (C4 x C2^2) whose M and N coinvariant ranks can agree.
SizeScreen([2000, 16]);;

Coin := function(V, autos)
  local sub, a, v;
  sub := TrivialSubgroup(V);
  for a in autos do
    for v in GeneratorsOfGroup(V) do
      sub := ClosureGroup(sub, v ^ -1 * Image(a, v));
    od;
  od;
  return Length(AbelianInvariants(V / sub));
end;

RankScan := function(ords)
  local V, A, elts, taus, alphas, n, eq, near, tau, alpha, beta, rM, rN, i, j;
  V := AbelianGroup(IsPcGroup, ords);
  A := AutomorphismGroup(V);
  elts := AsList(A);
  taus := Filtered(elts, g -> Order(g) in [2, 4]);
  alphas := Filtered(elts, g -> Order(g) <= 2);
  Print("# ", ords, " tau ", Length(taus), " inv ", Length(alphas), "\n");
  n := 0; eq := 0; near := 0;
  for tau in taus do
    for i in [1..Length(alphas)] do
      alpha := alphas[i];
      if alpha * tau <> tau * alpha then continue; fi;
      for j in [i + 1..Length(alphas)] do
        beta := alphas[j];
        if beta * tau <> tau * beta then continue; fi;
        if alpha * beta <> beta * alpha then continue; fi;
        if IsOne(alpha) or IsOne(beta) or IsOne(alpha * beta) then continue; fi;
        if not (Order(tau) = 4 or Order(alpha * tau) = 4 or Order(beta * tau) = 4) then
          # need some element of order 4 in the image of Q, else no C4 quotient direction of order 4
        fi;
        n := n + 1;
        rM := Coin(V, [alpha, beta]);
        rN := Coin(V, [tau]);
        # predicted ranks: M gets +2, N gets +1 if t survives
        if rM + 2 = rN + 1 then
          eq := eq + 1;
        elif rM + 2 = rN + 1 + 1 or rM + 2 + 1 = rN + 1 then
          near := near + 1;
        fi;
      od;
    od;
  od;
  Print("# ", ords, " triples ", n, " rank-equal ", eq, " off-by-one ", near, "\n");
end;

Print("RANK start\n");
RankScan([4, 4]);
RankScan([4, 2, 2]);
Print("RANK done\n");
QUIT;
