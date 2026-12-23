# A5 local claims on every nonabelian p-group with r>=2 in the given range.
# Claims are only asserted on equality edges a(Syl_p Aut)=a. Off-equality
# failures are recorded as controls, not refutations.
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

TestGroup := function(P, p, id, doAut)
  local Cen, S, F, r, d, a, Ms, M, t, badPhi, nNorm, A, Y, b, eq, Cbig, fiveFail, L0, x, hit;
  Cen := Centre(P); S := Omega(Cen, p, 1); F := FrattiniSubgroup(P);
  r := LogP(Size(S), p);
  if r < 2 then return 0; fi;
  d := LogP(Index(P, F), p);
  a := RankAt(P, p, 30);
  Ms := Filtered(NormalSubgroups(P),
          N -> IsElementaryAbelian(N) and Size(N) = p ^ a and IsSubgroup(N, S));
  badPhi := false;
  for M in Filtered(NormalSubgroups(P), N -> IsElementaryAbelian(N) and Size(N) = p ^ a) do
    if LogP(Size(ClosureGroup(M, F)), p) - LogP(Size(F), p) > 1 then
      badPhi := true;
    fi;
  od;
  # also non-normal maxima are expensive; check M Phi only for normal ones here
  nNorm := Length(Ms);
  fiveFail := false;
  for M in Ms do
    if Size(Centralizer(P, M)) > Size(M) then continue; fi;
    for L0 in MaximalSubgroups(M) do
      if not IsSubgroup(L0, S) or not IsNormal(P, L0) then continue; fi;
      if not IsSubgroup(L0, CommutatorSubgroup(P, M)) then continue; fi;
      # x outside M with [x,P]<=L0, [x,L0]=1, [x,M] a line in S
      hit := false;
      for x in GeneratorsOfGroup(P) do
        if x in M then continue; fi;
        if ForAll(GeneratorsOfGroup(P), g -> Comm(x, g) in L0)
           and ForAll(GeneratorsOfGroup(L0), l -> Comm(x, l) = One(P))
           and Size(Subgroup(P, List(GeneratorsOfGroup(M), y -> Comm(x, y)))) <= p then
          hit := true;
        fi;
      od;
      if hit then fiveFail := true; fi;
    od;
  od;
  eq := false; b := -1;
  if doAut and a >= d * r and IsSubgroup(F, S) then
    A := AutomorphismGroupPGroup(P);
    if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
      Y := A.agAutos;
    else
      Y := Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), p)));
    fi;
    b := RankAt(Y, p, a + 1);
    eq := b = a;
  fi;
  if nNorm > 1 or badPhi or fiveFail or not IsSubgroup(F, S) or a < d * r or eq then
    Print("CASE ", id, " d=", d, " r=", r, " a=", a, " dr=", d * r,
          " S<=Phi=", IsSubgroup(F, S), " MPhiBad=", badPhi,
          " nNormMax=", nNorm, " fiveHit=", fiveFail,
          " syl=", b, " EQUAL=", eq, " class=", NilpotencyClassOfGroup(P), "\n");
  fi;
  if eq then
    Print("EQUALITY-EDGE ", id, "\n");
    if not IsSubgroup(F, S) then Print("VIOLATION S<=Phi ", id, "\n"); fi;
    if a < d * r then Print("VIOLATION a>=dr ", id, "\n"); fi;
    if badPhi then Print("VIOLATION MPhi ", id, "\n"); fi;
    if nNorm > 1 then Print("VIOLATION unique-normal-max ", id, "\n"); fi;
    if fiveFail then Print("VIOLATION claim5 ", id, "\n"); fi;
  fi;
  return 1;
end;

RunRange := function(n, doAut)
  local p, i, c;
  p := SmallestRootInt(n);
  c := 0;
  Print("RANGE ", n, "\n");
  for i in [1 .. NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    if IsAbelian(P) then continue; fi;
    c := c + TestGroup(P, p, [n, i], doAut);
  od;
  Print("RANGE-DONE ", n, " r2groups=", c, "\n");
end;

Print("BEGIN LOCAL\n");
RunRange(16, true);
RunRange(32, true);
RunRange(27, true);
RunRange(81, true);
Print("END LOCAL\n");
QUIT;
