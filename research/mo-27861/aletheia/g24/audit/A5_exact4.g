# Exact ranks for the four order-256 candidates whose fast scan
# returned a lower bound strictly above d*r.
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

Print("BEGIN EXACT4\n");
for i in [201, 292, 295, 312] do
  P := SmallGroup(256, i);
  a := RankAt(P, 2, 30);
  A := AutomorphismGroupPGroup(P);
  if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
    Y := A.agAutos;
  else
    Y := Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), 2)));
  fi;
  b := RankAt(Y, 2, a + 2);
  Print("ID ", i, " a=", a, " syl=", b, " equal=", a = b, " |Aut|=", A.size, "\n");
od;
Print("END EXACT4\n");
QUIT;
