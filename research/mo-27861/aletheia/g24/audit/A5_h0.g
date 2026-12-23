# A5: counterexample to the bare claim "if lambda extends to P then h_0=1".
# When L0 <= Z(P), Q=P/M acts trivially, so H^1(Q,L0)=Hom(Q,L0)
# and dim = d(Q)*dim(L0). No cohomology package needed.
SetPrintFormattingStatus("*stdout*", false);;

LogP := function(n, p)
  if n <= 1 then return 0; fi;
  return LogInt(n, p);
end;

RankAt := function(G, p, target)
  local best, visit;
  best := 0;
  visit := function(C)
    local E, cc, c, D;
    if LogP(Size(C), p) <= best then return; fi;
    E := Omega(Centre(C), p, 1);
    best := Maximum(best, LogP(Size(E), p));
    if best >= target or IsAbelian(C) then return; fi;
    cc := Filtered(ConjugacyClasses(C),
            c -> Size(c) > 1 and Order(Representative(c)) = p);
    for c in cc do
      if best >= target then return; fi;
      D := Centralizer(C, Representative(c));
      if LogP(Size(D), p) > best then visit(D); fi;
    od;
  end;
  visit(G);
  return best;
end;

Extends := function(P, M, L0)
  local K;
  for K in MaximalSubgroups(P) do
    if IsSubgroup(K, L0) and not IsSubgroup(K, M) then return true; fi;
  od;
  return false;
end;

Hunt := function(n, p)
  local i, P, S, Z, a, M, L0, Q, dQ, h, hits, counters;
  hits := 0; counters := 0;
  for i in [1 .. NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    if IsAbelian(P) then continue; fi;
    Z := Centre(P); S := Omega(Z, p, 1);
    a := RankAt(P, p, 16);
    for M in NormalSubgroups(P) do
      if Size(M) <> p^a or not IsElementaryAbelian(M) then continue; fi;
      if not IsSubgroup(M, S) then continue; fi;
      for L0 in MaximalSubgroups(M) do
        if not IsSubgroup(L0, S) or not IsNormal(P, L0) then continue; fi;
        if not IsSubgroup(Z, L0) then continue; fi; # trivial action
        if not Extends(P, M, L0) then continue; fi;
        Q := P / M;
        dQ := LogP(Index(Q, FrattiniSubgroup(Q)), p);
        h := dQ * LogP(Size(L0), p);
        hits := hits + 1;
        if h <> 1 then
          counters := counters + 1;
          if counters <= 8 then
            Print("COUNTER h0=", h, " id=", [n, i],
                  " a=", a, " r=", LogP(Size(S), p),
                  " |L0|=", Size(L0), " d(P/M)=", dQ,
                  " |P/M|=", Size(Q), " class=", NilpotencyClassOfGroup(P), "\n");
          fi;
        fi;
      od;
    od;
  od;
  Print("SCAN ", n, " trivial-action extending pairs=", hits, " counters=", counters, "\n");
end;

Print("BEGIN H0\n");
Hunt(16, 2);
Hunt(32, 2);
Hunt(64, 2);
Hunt(27, 3);
Hunt(81, 3);
Print("END H0\n");
QUIT;
