SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Full-frame configs (all C_v ~ M ~ N): are star edges ever statistically harmonious?
Hist := X -> Collected(List(ConjugacyClasses(X), c -> [Order(Representative(c)), Size(c)]));
OrdHist := X -> Collected(List(X, Order));
Survey3 := function(n, rng)
  local i, P, Phi, nsC4, nsV, M, N, D, t, a, b, mv, C, idM, G, H, Y, cnt, ff, harmS, harmYS, v, l;
  cnt := 0; ff := 0; harmS := 0; harmYS := 0;
  for i in rng do
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) <> 3 then continue; fi;
    Phi := FrattiniSubgroup(P);
    nsC4 := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and IsCyclic(P/X));
    if nsC4 = [] then continue; fi;
    nsV := Filtered(NormalSubgroups(P), X -> Index(P,X)=4 and IsSubgroup(X,Phi));
    for M in nsC4 do
      idM := IdGroup(M);
      for N in nsV do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        if IdGroup(N) <> idM then continue; fi;
        cnt := cnt+1;
        D := Intersection(M,N);
        t := First(N, y -> not y^2 in D);
        a := First(M, y -> not y in D);
        b := First(M, y -> not y in ClosureGroup(D,a));
        mv := [a,b,a*b];
        C := List(mv, m -> ClosureGroup(D, t*m));
        if ForAny(C, X -> IdGroup(X) <> idM) then continue; fi;
        ff := ff+1;
        G := List(mv, m -> ClosureGroup(N, m));
        H := List(G, OrdHist);
        if H[1]=H[2] and H[2]=H[3] then
          harmS := harmS+1;
          Y := [ClosureGroup(C[1],C[2]), ClosureGroup(C[1],C[3]), ClosureGroup(C[2],C[3])];
          if ForAll(Y, X -> OrdHist(X) = H[1]) then harmYS := harmYS+1;
            Print("  allsix-uniform: ", IdGroup(P), " G ids ", List(G,IdGroup), " Y ids ", List(Y, IdGroup), "\n");
          fi;
        fi;
      od;
    od;
  od;
  Print("order ", n, " configs ", cnt, " fullframe ", ff, " star-ordhist-harmonious ", harmS, " all-six-uniform ", harmYS, "\n");
end;
Survey3(64, [1..NumberSmallGroups(64)]);
Survey3(128, [1..NumberSmallGroups(128)]);
Survey3(256, [1..2500]);
