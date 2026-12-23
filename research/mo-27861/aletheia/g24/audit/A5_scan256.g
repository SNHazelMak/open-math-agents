# A5: order-256 search for r>=2 edges with a(Syl_2 Aut)=a(P).
# Cheap filters first; Aut only on survivors of a>=d*r and b>=(d-1)*r.
SetPrintFormattingStatus("*stdout*", false);;
LoadPackage("autpgrp");;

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

SylowRank := function(P, p, a)
  local A, S, Y, b;
  A := AutomorphismGroupPGroup(P);
  if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
    Y := A.agAutos;
  else
    Y := SylowSubgroup(AutomorphismGroup(P), p);
    Y := Image(IsomorphismPcGroup(Y));
  fi;
  b := RankAt(Y, p, a + 1);
  return [b, LogP(Size(Y), p), LogP(A.size, p)];
end;

lo := 1; hi := NrSmallGroups(256);
Print("BEGIN 256 ", lo, " ", hi, "\n");
p := 2;
nCand := 0; nEq := 0; nAut := 0;
t0 := Runtime();
nSeen := 0; nR := 0;
for i in [lo .. hi] do
  if i mod 4000 = 0 then
    Print("WALK i=", i, " r2=", nR, " cand=", nCand, " ms=", Runtime() - t0, "\n");
  fi;
  P := SmallGroup(256, i);
  if IsAbelian(P) then continue; fi;
  nSeen := nSeen + 1;
  Cen := Centre(P); S := Omega(Cen, p, 1); F := FrattiniSubgroup(P);
  if not IsSubgroup(F, S) then continue; fi;
  r := LogP(Size(S), p);
  if r < 2 then continue; fi;
  nR := nR + 1;
  d := LogP(Index(P, F), p);
  if d * r > 1 + 8 - d then continue; fi;
  # necessary b filter, but record near-misses too
  Quot := P / Cen;
  bdim := LogP(Size(Omega(Centre(Quot), p, 1)), p);
  a := RankAt(P, p, d * r);
  if a < d * r then continue; fi;
  nCand := nCand + 1;
  Print("CAND ", i, " d=", d, " r=", r, " a>=", a, " b=", bdim,
        " needB=", (d - 1) * r,         " |Z|=", LogP(Size(Cen), p),
        " class=", NilpotencyClassOfGroup(P), "\n");
  if bdim < (d - 1) * r then continue; fi;
  nAut := nAut + 1;
  # RankAt stops at the target, so the filter value is only a lower bound.
  a := RankAt(P, p, 30);
  if a < d * r then continue; fi;
  info := SylowRank(P, p, a);
  Print("AUT ", i, " a=", a, " sylRank=", info[1], " sylLog=", info[2],
        " autLog=", info[3], "\n");
  if info[1] = a then
    nEq := nEq + 1;
    Print("EQUALITY ", i, " d=", d, " r=", r, " a=", a, "\n");
  fi;
  if nAut mod 5 = 0 then
    Print("PROGRESS i=", i, " cand=", nCand, " aut=", nAut, " eq=", nEq,
          " ms=", Runtime() - t0, "\n");
  fi;
od;
Print("TOTAL cand=", nCand, " aut=", nAut, " eq=", nEq, " ms=", Runtime() - t0, "\n");
QUIT;
