# Search equivariant actions of C4 x C2^2 on small abelian modules.
# P = V rtimes Q, Q abelian of type [4,2,2]. Sigma of order 3 cycling the three
# involutions and fixing the C4 action makes the three overgroups isomorphic.
SizeScreen([2000, 16]);;
LoadPackage("smallgrp");;

InvShort := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), RankPGroup(G),
          Size(Omega(G, 2, 1)), AbelianInvariants(FrattiniSubgroup(G))];
end;

HolSearch := function(ords)
  local V, gV, A, elts, ord3, taus, alphas, ntry, sigma, tau, alpha, beta, autos, Q, hom, P,
        t, x, y, D, M, N, G1, G2, G3, invM, invN, hit, i, j, k, s, ord, seen;
  V := AbelianGroup(IsPcGroup, ords);
  gV := GeneratorsOfGroup(V);
  A := AutomorphismGroup(V);
  Print("# Aut ", ords, " |A|=", Size(A), "\n");
  elts := Filtered(AsList(A), g -> Order(g) in [1, 2, 3, 4]);
  ord3 := Filtered(elts, g -> Order(g) = 3);
  taus := Filtered(elts, g -> Order(g) in [2, 4]);
  alphas := Filtered(elts, g -> Order(g) <= 2);
  Print("# ord3 ", Length(ord3), " tau ", Length(taus), " inv ", Length(alphas), "\n");
  ntry := 0; hit := 0; seen := 0;
  for sigma in ord3 do
    for tau in taus do
      if sigma * tau * sigma^-1 <> tau then continue; fi;
      for alpha in alphas do
        if alpha * tau <> tau * alpha then continue; fi;
        beta := sigma * alpha * sigma^-1;
        if beta * alpha <> alpha * beta then continue; fi;
        if Order(alpha * beta) > 2 then continue; fi;
        if IsOne(alpha) or IsOne(beta) or alpha = beta then continue; fi;
        # the third must be the remaining conjugate
        if sigma * beta * sigma^-1 <> alpha * beta and sigma * beta * sigma^-1 <> beta * alpha then
          continue;
        fi;
        ntry := ntry + 1;
        if ntry > 40 then
          Print("# cap tries ", ntry, " hits ", hit, "\n");
          return hit;
        fi;
        Q := AbelianGroup(IsPcGroup, [4, 2, 2]);
        hom := GroupHomomorphismByImages(Q, Group([tau, alpha, beta]),
                 GeneratorsOfGroup(Q), [tau, alpha, beta]);
        if hom = fail then continue; fi;
        P := SemidirectProduct(Q, hom, V);
        # embeddings: GAP SemidirectProduct(Q, hom, V) has Q acting on V.
        # Embedding(P,1) is Q, Embedding(P,2) is V? Check documentation.
        # Actually SemidirectProduct(G, alpha, N) : G acts on N, Embedding 1 = G, 2 = N.
        D := Image(Embedding(P, 2));
        t := Image(Embedding(P, 1), GeneratorsOfGroup(Q)[1]);
        x := Image(Embedding(P, 1), GeneratorsOfGroup(Q)[2]);
        y := Image(Embedding(P, 1), GeneratorsOfGroup(Q)[3]);
        N := ClosureGroup(D, t);
        M := ClosureGroup(D, [x, y]);
        G1 := ClosureGroup(N, x);
        G2 := ClosureGroup(N, y);
        G3 := ClosureGroup(N, x * y);
        invM := InvShort(M); invN := InvShort(N);
        seen := seen + 1;
        if invM = invN then
          hit := hit + 1;
          Print("HIT ", ords, " |P|=", Size(P), " exp=", Exponent(P),
                " abP=", AbelianInvariants(P),
                " inv=", invM, " G=", [InvShort(G1), InvShort(G2), InvShort(G3)], "\n");
        elif seen <= 3 then
          Print("miss ", ords, " M=", invM, " N=", invN, "\n");
        fi;
      od;
    od;
  od;
  Print("# done ", ords, " tries ", ntry, " seen ", seen, " hits ", hit, "\n");
  return hit;
end;

Print("HOL start\n");
HolSearch([4, 4]);
HolSearch([4, 4, 2]);
HolSearch([4, 4, 4]);
Print("HOL done\n");
QUIT;
