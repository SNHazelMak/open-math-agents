# Referee test 1: index-two Clifford indicator formulas and the D-level normalized-indicator law.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
OnlyFunctions:=true;;
Read("evolve/evaluate.g");;

# value lookup of class functions of a subgroup H on arbitrary elements of H
MakeEval := function(H)
  local tbl, cls, els, idx, i, e;
  tbl := CharacterTable(H); cls := ConjugacyClasses(tbl);
  els := AsSSortedList(H); idx := [];
  for i in [1..Length(cls)] do for e in AsList(cls[i]) do idx[Position(els, e)] := i; od; od;
  return rec(tbl:=tbl, f:=g -> idx[Position(els, g)]);
end;;

bad := 0;; tests := 0;; avanish := 0;;
TestIndexTwo := function(G, N)
  local EN, tblG, irrN, irrG, x, k, kmax, chi, nu, a, above, psi, res, ind, xs, chix, chibar, Gl, i;
  EN := MakeEval(N); tblG := CharacterTable(G);
  irrN := Irr(EN.tbl); irrG := Irr(tblG);
  x := First(GeneratorsOfGroup(G), g -> not g in N);
  Gl := AsList(G);
  xs := Filtered(Gl, g -> not g in N);
  kmax := Log2Int(Exponent(G));
  for chi in irrN do
    chix := List(ConjugacyClasses(EN.tbl), c -> chi[EN.f(x * Representative(c) * x^-1)]);
    chibar := ComplexConjugate(ValuesOfClassFunction(chi));
    res := List(irrG, p -> ScalarProduct(EN.tbl, RestrictedClassFunction(p, EN.tbl), chi));
    above := Filtered([1..Length(irrG)], i -> res[i] <> 0);
    for k in [1..kmax] do
      tests := tests + 1;
      nu := Sum(AsList(N), g -> chi[EN.f(g^(2^k))]) / Size(N);
      a := Sum(xs, g -> chi[EN.f(g^(2^k))]) / Size(N);
      ind := List(above, i -> Indicator(tblG, [irrG[i]], 2^k)[1]);
      if chix = ValuesOfClassFunction(chi) then
        if Length(above) <> 2 or ForAny(ind, v -> v <> (nu + a)/2) then bad := bad + 1; Print("BAD fixed ", IdGroup(G), "\n"); fi;
      else
        if Length(above) <> 1 or ind[1] <> nu + a then bad := bad + 1; Print("BAD orbit ", IdGroup(G), "\n"); fi;
      fi;
      if k = 1 and chix <> chibar then
        avanish := avanish + 1;
        if a <> 0 then bad := bad + 1; Print("BAD a_{v,1} nonzero ", IdGroup(G), "\n"); fi;
      fi;
    od;
  od;
end;;

# D-level law: for each rho in Irr(D) and X in {M,N,G_v}: all psi above rho have the same degree,
# sum of psi(1)^2 over psi above rho equals d^2 [Q:B] |Q| (B = inertia of rho mod D),
# and for k>=2 (and k=1 when X=M) Ind_{2^k}(psi)/psi(1) = (1/(|X| d)) sum_x rho(x^{2^k}).
bad2 := 0;; tests2 := 0;;
TestDLaw := function(X, D, isM)
  local ED, tblX, irrX, rho, d, res, above, Q, B, degs, k, kmax, b, i, inert, xl;
  ED := MakeEval(D); tblX := CharacterTable(X); irrX := Irr(tblX);
  kmax := Log2Int(Exponent(X)); xl := AsList(X);
  for rho in Irr(ED.tbl) do
    d := rho[1];
    res := List(irrX, p -> ScalarProduct(ED.tbl, RestrictedClassFunction(p, ED.tbl), rho));
    above := Filtered([1..Length(irrX)], i -> res[i] <> 0);
    inert := Filtered(RightTransversal(X, D), g -> ForAll(ConjugacyClasses(ED.tbl), c -> rho[ED.f(g*Representative(c)*g^-1)] = rho[ED.f(Representative(c))]));
    Q := Index(X, D); B := Length(inert);
    degs := List(above, i -> irrX[i][1]);
    tests2 := tests2 + 1;
    if Length(Set(degs)) <> 1 or Sum(degs, z -> z^2) <> d^2 * (Q/B) * Q then bad2 := bad2 + 1; Print("BAD degree law\n"); fi;
    for k in [1..kmax] do
      if k = 1 and not isM then continue; fi;
      b := Sum(xl, g -> rho[ED.f(g^(2^k))]) / (Size(X) * d);
      if ForAny(above, i -> Indicator(tblX, [irrX[i]], 2^k)[1] / irrX[i][1] <> b) then bad2 := bad2 + 1; Print("BAD normalized indicator k=", k, "\n"); fi;
    od;
  od;
end;;

for n in [16, 32, 64] do
  for i in [1..NumberSmallGroups(n)] do
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    for N in Filtered(MaximalSubgroups(G), h -> true){[1..Minimum(3, Length(MaximalSubgroups(G)))]} do
      TestIndexTwo(G, N);
    od;
  od;
  Print("order ", n, " index-two tests ", tests, " a-vanish checks ", avanish, " bad ", bad, "\n");
od;

# Case-2 markings for the D-level law (no isomorphism requirement)
cnt := 0;;
for n in [64, 128] do
  for i in [1..NumberSmallGroups(n)] do
    if cnt >= 12 * (n/64) then break; fi;
    P := SmallGroup(n, i);
    if RankPGroup(P) < 3 or IsAbelian(P) then continue; fi;
    Ms := EvKernelsToC4(P); tt := EvTriples(P);
    if Ms = [] then continue; fi;
    done := false;
    for tr in tt[2] do
      if done then break; fi;
      for M in Ms do
        if Size(ClosureGroup(M, tr[1])) = Size(P) and not IsAbelian(Intersection(M, tr[1])) then
          D := Intersection(M, tr[1]);
          TestDLaw(M, D, true); TestDLaw(tr[1], D, false);
          for j in tr[2] do TestDLaw(tt[1][j], D, false); od;
          cnt := cnt + 1; done := true; break;
        fi;
      od;
    od;
  od;
  Print("order ", n, " markings ", cnt, " D-law tests ", tests2, " bad ", bad2, "\n");
od;
Print("DONE indicators bad=", bad, " bad2=", bad2, "\n");
