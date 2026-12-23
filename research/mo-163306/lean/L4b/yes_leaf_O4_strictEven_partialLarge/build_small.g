# Build rank-equal split extensions and compare M, N, and the three overgroups.
SizeScreen([2000, 16]);;
LoadPackage("smallgrp");;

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

Inv := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), Size(Omega(G, 2, 1)), NilpotencyClassOfGroup(G),
          RankPGroup(G)];
end;

BuildScan := function(ords, limit)
  local V, A, elts, taus, alphas, ord3, n, built, same, gsame, tau, alpha, beta,
        sigma, Q, hom, P, embQ, embV, gens, t, x, y, D, M, N, G1, G2, G3, i, j;
  V := AbelianGroup(IsPcGroup, ords);
  A := AutomorphismGroup(V);
  elts := AsList(A);
  taus := Filtered(elts, g -> Order(g) in [2, 4]);
  alphas := Filtered(elts, g -> Order(g) <= 2);
  ord3 := Filtered(elts, g -> Order(g) = 3);
  Print("# ", ords, " |A|=", Size(A), " ord3=", Length(ord3), "\n");
  n := 0; built := 0; same := 0; gsame := 0;
  for tau in taus do
    for i in [1..Length(alphas)] do
      alpha := alphas[i];
      if alpha * tau <> tau * alpha then continue; fi;
      for j in [i + 1..Length(alphas)] do
        beta := alphas[j];
        if beta * tau <> tau * beta or alpha * beta <> beta * alpha then continue; fi;
        if IsOne(alpha) or IsOne(beta) or IsOne(alpha * beta) then continue; fi;
        if Coin(V, [alpha, beta]) + 2 <> Coin(V, [tau]) + 1 then continue; fi;
        # prefer a symmetry cycling the three involutions and fixing tau
        sigma := First(ord3, s -> s * tau * s ^ -1 = tau and s * alpha * s ^ -1 = beta
                              and (s * beta * s ^ -1 = alpha * beta or s * beta * s ^ -1 = beta * alpha));
        n := n + 1;
        if sigma = fail and n > limit then continue; fi;
        if built >= 25 then continue; fi;
        Q := AbelianGroup(IsPcGroup, [Order(tau), 2, 2]);
        hom := GroupHomomorphismByImages(Q, Group([tau, alpha, beta]),
                 GeneratorsOfGroup(Q), [tau, alpha, beta]);
        if hom = fail then continue; fi;
        P := SemidirectProduct(Q, hom, V);
        embQ := Embedding(P, 1); embV := Embedding(P, 2);
        gens := GeneratorsOfGroup(Q);
        t := Image(embQ, gens[1]); x := Image(embQ, gens[2]); y := Image(embQ, gens[3]);
        D := Image(embV);
        M := ClosureGroup(D, [x, y]);
        N := ClosureGroup(D, t);
        G1 := ClosureGroup(N, x); G2 := ClosureGroup(N, y); G3 := ClosureGroup(N, x * y);
        built := built + 1;
        if Inv(M) = Inv(N) then
          same := same + 1;
          Print("MN ", ords, " sym=", sigma <> fail, " |P|=", Size(P),
                " inv=", Inv(M), "\n");
          if Inv(G1) = Inv(G2) and Inv(G1) = Inv(G3) then
            gsame := gsame + 1;
            Print("  G-match sym=", sigma <> fail, " G=", Inv(G1), "\n");
            if Size(P) <= 256 then
              Print("  Id M/N ", IdGroup(M), IdGroup(N), " G ", IdGroup(G1), IdGroup(G2), IdGroup(G3), "\n");
            fi;
          else
            Print("  G-split ", Inv(G1), Inv(G2), Inv(G3), " sym=", sigma <> fail, "\n");
          fi;
        elif built <= 4 then
          Print("miss ", Inv(M), " vs ", Inv(N), " sym=", sigma <> fail, "\n");
        fi;
      od;
    od;
  od;
  Print("# ", ords, " rank-eq ", n, " built ", built, " MN ", same, " G ", gsame, "\n");
end;

Print("BUILD start\n");
BuildScan([4, 4], 30);
BuildScan([4, 2, 2], 20);
Print("BUILD done\n");
QUIT;
