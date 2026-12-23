SizeScreen([4000,24]);
LoadPackage("smallgrp");
# For Case-2 configurations (P,M,N) with M~N, record the iso types of the 6 maximal
# subgroups != K containing D (G_v and X_v paired on lines through K) and of the four N_g.
Fano := function(n, ids)
  local id, P, Phi, NS, Ns, Ms, N, M, D, K, maxD, Gs, Xs, L, X, Ng, rec1, cnt, pat, tally, key, i, G, KG;
  tally := rec(); cnt := 0;
  for id in ids do
    P := SmallGroup(n, id);
    if IsAbelian(P) then continue; fi;
    Phi := FrattiniSubgroup(P);
    NS := NormalSubgroups(P);
    Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,Phi));
    Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));
    for N in Ns do
      for M in Ms do
        if Size(ClosureGroup(M,N)) <> Size(P) then continue; fi;
        if IdGroup(M) <> IdGroup(N) then continue; fi;
        D := Intersection(M,N);
        K := ClosureGroup(M, Phi);
        maxD := Filtered(NS, U -> Index(P,U)=2 and IsSubset(U,D));
        Gs := Filtered(maxD, U -> IsSubset(U,N));
        Xs := [];
        for G in Gs do
          KG := Intersection(K,G);
          X := Filtered(maxD, U -> IsSubset(U,KG) and U<>K and U<>G);
          Add(Xs, X[1]);
        od;
        Ng := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,D) and IsElementaryAbelian(P/U) and not IsSubset(K,U));
        pat := [List(Gs, g->IdGroup(g)[2]), List(Xs, x->IdGroup(x)[2]),
                List(Ng, u->IdGroup(u)[2]), IdGroup(N)[2]];
        cnt := cnt+1;
        Print("CFG ", n, " ", id, " G=", pat[1], " X=", pat[2], " Ng=", pat[3], " N=", pat[4], "\n");
      od;
    od;
  od;
  Print("TOTAL ", n, " ", cnt, "\n");
end;
Fano(32, [1..51]);
Fano(64, [1..267]);
Fano(128, [1..2328]);
QUIT;
