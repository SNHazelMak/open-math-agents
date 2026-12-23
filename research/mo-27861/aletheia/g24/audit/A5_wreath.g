# A5: wreath and central products with r>=2, plus structure of the order-8 edges.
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

Report := function(tag, P, p)
  local Cen, S, F, r, d, a, A, Y, b, syl, autlog;
  if P = fail or not IsPGroup(P) then
    Print(tag, " FAIL\n");
    return;
  fi;
  Cen := Centre(P); S := Omega(Cen, p, 1); F := FrattiniSubgroup(P);
  r := LogP(Size(S), p); d := LogP(Index(P, F), p);
  a := RankAt(P, p, d * r + 3);
  Print(tag, " |P|=", Size(P), " struct=", StructureDescription(P),
        " d=", d, " r=", r, " a=", a, " dr=", d * r,
        " S<=Phi=", IsSubgroup(F, S), " class=", NilpotencyClassOfGroup(P), "\n");
  if r < 2 or a < d * r then
    Print(tag, " not an r>=2 equality candidate\n");
    return;
  fi;
  A := AutomorphismGroupPGroup(P);
  if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
    Y := A.agAutos;
    autlog := LogP(A.size, p);
    syl := autlog;
  else
    Y := Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), p)));
    autlog := LogP(Size(AutomorphismGroup(P)), p);
    syl := LogP(Size(Y), p);
  fi;
  b := RankAt(Y, p, a + 1);
  Print(tag, " SYL a=", a, " b=", b, " sylLog=", syl, " autLog=", autlog, "\n");
  if b = a then
    Print(tag, " EQUALITY EDGE\n");
  fi;
end;

C := function(n)
  return CyclicGroup(IsPermGroup, n);
end;

Print("BEGIN WREATH\n");
Print("order8 ids:\n");
Report("SG8-3", SmallGroup(8, 3), 2);
Report("SG8-4", SmallGroup(8, 4), 2);
Report("SG8-5", SmallGroup(8, 5), 2);

Report("C2wrC4", Image(IsomorphismPcGroup(WreathProduct(C(2), C(4)))), 2);
Report("C2wrC2", Image(IsomorphismPcGroup(WreathProduct(C(2), C(2)))), 2);
Report("V4wrC2", Image(IsomorphismPcGroup(WreathProduct(ElementaryAbelianGroup(IsPermGroup, 4), C(2)))), 2);
Report("C3wrC3", Image(IsomorphismPcGroup(WreathProduct(C(3), C(3)))), 3);
Report("C3wrC9", Image(IsomorphismPcGroup(WreathProduct(C(3), C(9)))), 3);
Report("C5wrC5", Image(IsomorphismPcGroup(WreathProduct(C(5), C(5)))), 5);

# Central product of D8 and Q8, centres identified: order 32, already in small range,
# but record the Sylow rank explicitly.
CentralProductDiag := function(A, B, p)
  local Dp, ZA, ZB, a, b, N;
  Dp := DirectProduct(A, B);
  ZA := Omega(Centre(A), p, 1);
  ZB := Omega(Centre(B), p, 1);
  if LogP(Size(ZA), p) < 1 or LogP(Size(ZB), p) < 1 then return fail; fi;
  a := Image(Embedding(Dp, 1), MinimalGeneratingSet(ZA)[1]);
  b := Image(Embedding(Dp, 2), MinimalGeneratingSet(ZB)[1]);
  N := Subgroup(Dp, [a * b ^ -1]);
  if not IsNormal(Dp, N) then return fail; fi;
  return Image(IsomorphismPcGroup(Dp / N));
end;

Report("D8oQ8", CentralProductDiag(DihedralGroup(8), QuaternionGroup(8), 2), 2);
Report("D8oD8", CentralProductDiag(DihedralGroup(8), DihedralGroup(8), 2), 2);

# Exponent-p class 2, p=3, d=3, r=2, order 3^5. a cannot meet dr=6.
# Class 3 pc group: <x,y | x^9, y^9, [x,y]=z, z^3, [z,x]=c, [z,y]=d, c^3, d^3,
# c,d central, and powers into the centre>.
F := FreeGroup("x", "y");
# Use a polycyclic presentation through a semidirect product of C9 x C9 by C9
# with a non-trivial action that leaves a rank-2 centre.
Print("END WREATH\n");
QUIT;
