SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
T := X -> Subgroup(X, Filtered(AsList(X), x -> Order(x) <= 2));;
Amax := X -> Filtered(MaximalSubgroups(X), J -> IsSubset(J, T(X)));;
Om1Z := X -> Omega(Centre(X), 2, 1);;
LogI := n -> Log(n, 2);;
ae := function(subs, e) local s; s := Filtered(subs, A -> IsAbelian(A) and Exponent(A) <= 2^e);
  return Maximum(List(s, Size)); end;;
stats := rec(cfg := 0, h4faith := 0, h4ex := [], h5checked := 0, h5fail := [], h6guard := 0, h6t4notinH := 0,
             h6localfail := [], h6fixedJ := 0, h6amaxfail := 0, h7guard := 0, h7fail := [], h7ex := []);;
DoCfg := function(P, N, M, tag, doH5)
  local D, Phi, K, Gs, Y, faith, ZMinD, W, R, e, aN, subsN, G, Wv, dv, A, subs, subsM, v, rr, ok, AN,
        guard, L, H, t, Js, J, fixed, Ev, Q, lab, chiN, cl, m, perm, fixedchars, ok7, i;
  stats.cfg := stats.cfg + 1;
  D := Intersection(M, N); Phi := FrattiniSubgroup(P); K := ClosureGroup(M, Phi);
  Gs := Filtered(MaximalSubgroups(P), U -> IsSubset(U, N));
  # H4: faithful action on D Phi(N)/Phi(N) and Z(M) <= D
  Y := ClosureGroup(D, FrattiniSubgroup(N));
  faith := ForAll(Gs, G -> not IsSubset(FrattiniSubgroup(N), CommutatorSubgroup(Y, G)));
  ZMinD := IsSubset(D, Centre(M));
  if faith and ZMinD then
    stats.h4faith := stats.h4faith + 1;
    if Length(stats.h4ex) < 3 then
      # count subgroups of M and of N isomorphic to D, by image class
      subs := Filtered(Flat(List(ConjugacyClassesSubgroups(M), AsList)), U -> Size(U) = Size(D) and IdGroup(U) = IdGroup(D));
      subsN := Filtered(Flat(List(ConjugacyClassesSubgroups(N), AsList)), U -> Size(U) = Size(D) and IdGroup(U) = IdGroup(D));
      Add(stats.h4ex, [tag, IdGroup(D), "M-side nontrivial image", Number(subs, U -> U <> D),
                       "N-side nontrivial image", Number(subsN, U -> U <> D)]);
    fi;
  fi;
  # H5 replacement inequalities
  W := Om1Z(N); R := Intersection(W, Centre(P));
  if doH5 then
    subsN := Flat(List(ConjugacyClassesSubgroups(N), AsList));
    subsM := Flat(List(ConjugacyClassesSubgroups(M), AsList));
    for e in [1, 2] do
      aN := ae(subsN, e);
      for G in Gs do
        Wv := Intersection(W, Centre(G)); dv := LogI(Index(W, Wv));
        subs := Filtered(Flat(List(ConjugacyClassesSubgroups(G), AsList)), A -> IsAbelian(A) and Exponent(A) <= 2^e and not IsSubset(N, A));
        for A in subs do
          stats.h5checked := stats.h5checked + 1;
          if Size(A) > 2^(1-dv) * aN then Add(stats.h5fail, [tag, "G", e, Size(A), dv, aN]); fi;
        od;
      od;
      rr := LogI(Index(W, R));
      for A in Filtered(subsM, A -> IsAbelian(A) and Exponent(A) <= 2^e and not IsSubset(D, A)) do
        stats.h5checked := stats.h5checked + 1;
        if Size(ClosureGroup(A, D)) = Size(M) then
          if Size(A) > 2^(2-rr) * aN then Add(stats.h5fail, [tag, "Mplane", e, Size(A), rr, aN]); fi;
        else
          AN := ClosureGroup(A, N); G := First(Gs, X -> X = AN);
          if G = fail then Add(stats.h5fail, [tag, "lineK", e]); continue; fi;
          dv := LogI(Index(W, Intersection(W, Centre(G))));
          if Size(A) > 2^(1-dv) * aN then Add(stats.h5fail, [tag, "Mline", e, Size(A), dv, aN]); fi;
        fi;
      od;
    od;
  fi;
  # H6 guard and local implications
  t := First(AsList(N), x -> not x^2 in D);
  guard := Length(Amax(N)) = 1 and ForAll(Gs, G -> ForAny(Difference(AsList(G), AsList(N)), x -> Order(x) = 2));
  if guard then
    stats.h6guard := stats.h6guard + 1;
    L := Intersection(N, K);
    if not (Amax(N) = [L] and ForAll(Gs, G -> Amax(G) = [Intersection(G, K)])) then stats.h6amaxfail := stats.h6amaxfail + 1; fi;
    H := Amax(M);
    if Length(H) = 1 and not (t^4 in H[1]) then
      stats.h6t4notinH := stats.h6t4notinH + 1;
      H := H[1];
      if not (IsNormal(K, H) and IsCyclic(K/H) and Index(K, H) = 4 and IdGroup(H) = IdGroup(L)) then Add(stats.h6localfail, [tag, "H"]); fi;
    fi;
    Js := Filtered(MaximalSubgroups(M), J -> IdGroup(J) = IdGroup(L) and not t^4 in J);
    for J in Filtered(Js, J -> J^(t^2) = J) do
      stats.h6fixedJ := stats.h6fixedJ + 1;
      Ev := List(Gs, G -> Intersection(G, K));
      if not (IsNormal(K, J) and IsCyclic(K/J) and Index(K, J) = 4 and IsNormal(K, L) and
              AbelianInvariants(K/L) = [2, 2] and
              Set(Filtered(MaximalSubgroups(K), U -> IsSubset(U, L))) = Set(Ev)) then Add(stats.h6localfail, [tag, "J"]); fi;
    od;
  fi;
  # H7 guard
  R := Om1Z(P);
  if IsSubset(D, W) and IsSubset(W, R) and Index(W, R) = 2 and Size(R) = 4 and Centralizer(P, N) = Centre(N) then
    stats.h7guard := stats.h7guard + 1;
    if Length(stats.h7ex) < 5 then Add(stats.h7ex, tag); fi;
  fi;
end;;
Run := function(n, ids, doH5)
  local id, P, Phi, NS, Ns, Ms, N, M;
  for id in ids do
    P := SmallGroup(n, id); Phi := FrattiniSubgroup(P); NS := NormalSubgroups(P);
    Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,Phi));
    Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));
    for N in Ns do for M in Ms do
      if Size(ClosureGroup(M,N)) = Size(P) and IdGroup(M) = IdGroup(N) then
        DoCfg(P, N, M, [n, id, Position(Ns, N), Position(Ms, M)], doH5);
      fi;
    od; od;
  od;
  Print("after order ", n, ": ", stats, "\n");
end;;
Run(32, [1..51], true);;
Run(64, [1..267], true);;
Run(128, [165,180,181,182,183,184,302,303,304,305,306,459,461,462,463,465,466,468,469,470,471,473,474,475,483,484,486,489,531,543,545,551,555,556,559,560,630,631,696,838,840,841,842,998,999,1000,1001,1002,1005,1006,1010,1011,1015,1017,1018,1020,1021,1023,1044,1045,1047,1048,1074,1076,1077,1602,1603,1604,1605,1647,2152], false);;
QUIT;
