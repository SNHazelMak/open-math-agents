Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# MUTANT of screen for claim L2p4: strict inequality claimed for ALL class-2 P
# (hypothesis 'noncyclic centre' dropped). Must print SCREEN FAIL (e.g. D8 = SmallGroup(8,3): class 2, cyclic centre, a_2(Aut D8) = a_2(D8) = 2).
#  (1) a_p(Aut P) >= a_p(P) for nonabelian P; strict if P has a nontrivial abelian
#      direct factor, or class 2 with noncyclic centre.
#  (2) If equality holds, every nonnormal max-rank elementary abelian M gives
#      dim Hom_P(N/L, F_p) = 1, N = normal closure of M, L = Omega_1(Z(N)).
#      Tested on all P; contrapositive: dim <> 1 for some such M forces strictness.
#  (3) Among nonabelian 2-groups with 2-group Aut (here all of order <= 64), only D8 fails a_2(Aut^2 P) > a_2(P).
HasAbFactorL2 := P -> ForAny(DirectFactorsOfGroup(P), F -> IsAbelian(F) and Size(F) > 1);
L2P4_STRICT_RULE := function(P)
  # MUTANT: "noncyclic centre" hypothesis dropped -- strictness for every class-2 P
  return HasAbFactorL2(P) or
         NilpotencyClassOfGroup(P) = 2;
end;
AbRankL2 := function(A, p) return Number(AbelianInvariants(A), q -> q mod p = 0); end;
# a_p(H) for a p-group H, with early exit once >= target (exact if target=infinity).
RankAtLeastL2 := function(H, p, target)
  local memo, rec1;
  memo := [];
  rec1 := function(K)
    local best, cl, x, C, r, m, found;
    if IsAbelian(K) then return AbRankL2(K, p); fi;
    best := AbRankL2(Center(K), p);
    if best >= target then return best; fi;
    for cl in ConjugacyClasses(K) do
      x := Representative(cl);
      if Size(cl) > 1 and x^p = One(K) then
        C := Centralizer(K, x);
        if LogInt(Size(C), p) > best then
          found := false;
          for m in memo do
            if m[1] = Size(C) and m[2] = C then r := m[3]; found := true; break; fi;
          od;
          if not found then r := rec1(C); Add(memo, [Size(C), C, r]); fi;
          if r > best then best := r; fi;
          if best >= target then return best; fi;
        fi;
      fi;
    od;
    return best;
  end;
  return rec1(H);
end;
# Certified lower bound: rank of an explicitly constructed elementary abelian subgroup.
GreedyRankL2 := function(S, p, target, trials)
  local best, t, E, C, k, y, x, ok;
  best := 0;
  for t in [1..trials] do
    E := Omega(Center(S), p, 1);
    repeat
      C := Centralizer(S, E); ok := false;
      for k in [1..30] do
        y := PseudoRandom(C);
        if Order(y) > 1 then
          x := y^(Order(y)/p);
          if not x in E then E := ClosureGroup(E, x); ok := true; break; fi;
        fi;
      od;
    until not ok;
    if not (IsElementaryAbelian(E) and IsPGroup(E) and PrimePGroup(E) = p) then
      ScreenFail("harness: greedy produced non-elementary-abelian subgroup");
    fi;
    best := Maximum(best, LogInt(Size(E), p));
    if best >= target then return best; fi;
  od;
  return best;
end;
SylPcL2 := function(X, p) local S; S := SylowSubgroup(X, p);
  if Size(S) > 1 and not IsPcGroup(S) then S := Image(IsomorphismPcGroup(S)); fi; return S; end;
# 1 if a_p(X) > a, 0 if a_p(X) = a, -1 if a_p(X) < a
CompareRankL2 := function(X, p, a)
  local S;
  S := SylPcL2(X, p);
  if Size(S) = 1 then if a = 0 then return 0; else return -1; fi; fi;
  if GreedyRankL2(S, p, a+1, 4) > a then return 1; fi;
  if RankAtLeastL2(S, p, a+1) > a then return 1; fi;
  if RankAtLeastL2(S, p, a) >= a then return 0; fi;
  return -1;
end;
InvDimL2 := function(P, M, p)
  local N, L, K;
  N := NormalClosure(P, M);
  L := Omega(Center(N), p, 1);
  if not ForAll(GeneratorsOfGroup(L), z -> z^p = One(P)) then ScreenFail("harness: L"); fi;
  K := ClosureGroup(ClosureGroup(L, FrattiniSubgroup(N)), CommutatorSubgroup(N, P));
  return LogInt(Index(N, K), p);
end;
BruteRankL2 := function(G, p)
  return Maximum(Concatenation([0], List(Filtered(List(ConjugacyClassesSubgroups(G), Representative),
           H -> IsElementaryAbelian(H)), H -> LogInt(Size(H), p))));
end;

RunL2p4 := function()
  local t0, n, p, P, aP, A, cmp, ok, strictReq, Ms, dims, M, cnt, A2, D8, ids, i;
  cnt := rec(groups := 0, strictReq := 0, equality := 0, nonnormalM := 0,
             dimNot1 := 0, dim1eq := 0, aut2 := 0);
  t0 := Runtime();
  # harness self-check of the rank routine against brute force
  for n in [8, 16, 32, 27, 81] do
    p := SmallestRootInt(n);
    for P in AllSmallGroups(n) do
      if RankAtLeastL2(P, p, infinity) <> BruteRankL2(P, p) then
        ScreenFail(Concatenation("harness: rank routine wrong on ", String(IdGroup(P))));
      fi;
    od;
  od;
  # known answers
  if CompareRankL2(AutSucc(SmallGroup(8,3)), 2, 2) <> 0 then ScreenFail("harness: a2(Aut D8) <> 2"); fi;
  if CompareRankL2(AutSucc(SmallGroup(8,4)), 2, 1) <> 1 then ScreenFail("harness: a2(Aut Q8) <= 1"); fi;
  if CompareRankL2(SymmetricGroup(4), 2, 2) <> 0 then ScreenFail("harness: a2(S4) <> 2"); fi;
  Print("harness checks OK ", Runtime()-t0, "\n");

  # Part (1)+(2)
  for n in [8, 16, 32, 64, 27, 81, 243, 125, 625] do
    p := SmallestRootInt(n);
    for P in AllSmallGroups(n, IsAbelian, false) do
      cnt.groups := cnt.groups + 1;
      aP := RankAtLeastL2(P, p, infinity);
      A := AutSucc(P);
      cmp := CompareRankL2(A, p, aP);
      if cmp < 0 then
        ScreenFail(Concatenation("a_p(Aut P) < a_p(P) for ", String(IdGroup(P))));
      fi;
      strictReq := L2P4_STRICT_RULE(P);
      if strictReq then
        cnt.strictReq := cnt.strictReq + 1;
        if cmp = 0 then
          ScreenFail(Concatenation("strictness predicted but equality for ", String(IdGroup(P))));
        fi;
      fi;
      if cmp = 0 then cnt.equality := cnt.equality + 1; fi;
      Ms := Filtered(List(ConjugacyClassesSubgroups(P), Representative),
              M -> Size(M) = p^aP and IsElementaryAbelian(M) and not IsNormal(P, M));
      if Length(Ms) > 0 then cnt.nonnormalM := cnt.nonnormalM + 1; fi;
      for M in Ms do
        if InvDimL2(P, M, p) <> 1 then
          cnt.dimNot1 := cnt.dimNot1 + 1;
          if cmp = 0 then
            ScreenFail(Concatenation("equality but invariant-hom dim <> 1 for ", String(IdGroup(P))));
          fi;
        elif cmp = 0 then
          cnt.dim1eq := cnt.dim1eq + 1;
        fi;
      od;
    od;
    Print("order ", n, " done, t=", Runtime()-t0, " ", cnt, "\n");
  od;

  # Part (3): Aut^2 for 2-groups with 2-group Aut
  D8 := SmallGroup(8,3);
  for n in [8, 16, 32, 64] do
    ids := [1..NrSmallGroups(n)];
    for i in ids do
      P := SmallGroup(n, i);
      if not IsAbelian(P) then
        A := AutSucc(P);
        if IsPGroup(A) and PrimePGroup(A) = 2 or Size(A) = 1 then
          cnt.aut2 := cnt.aut2 + 1;
          aP := RankAtLeastL2(P, 2, infinity);
          A2 := AutSucc(A);
          cmp := CompareRankL2(A2, 2, aP);
          if IdGroup(P) = [8,3] then
            if cmp <> 0 then ScreenFail("D8 should fail a2(Aut^2 P) > a2(P)"); fi;
          elif cmp <> 1 then
            ScreenFail(Concatenation("a2(Aut^2 P) > a2(P) fails for ", String(IdGroup(P))));
          fi;
        fi;
      fi;
    od;
    Print("aut2 order ", n, " done, t=", Runtime()-t0, " ", cnt, "\n");
  od;
  if cnt.strictReq = 0 or cnt.equality = 0 or cnt.aut2 = 0 then
    ScreenFail("harness: hypotheses never exercised");
  fi;
  Print("summary ", cnt, " time ", Runtime()-t0, "\n");
end;
RunL2p4();
ScreenPass();
