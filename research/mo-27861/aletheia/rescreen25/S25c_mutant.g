Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# S25c: V finite p-group, M finite F_p V-module, S = M^V, r = dim S, F = M/S,
# d = d(V), h = dim H^1(V,M).  CLAIM: dim F^V >= r*d - h.
# (Also checks the companion consequence dim F^V <= r*d, from F^V -> H^1(V,S).)
# MUTANT FILE: OFFSET = 1, i.e. the false strengthening dim F^V >= r*d - h + 1.
OFFSET := 1;;
CLAIMNAME := "MUTANT (off by one): dim F^V >= r*d - h + 1";;
Reset(GlobalMersenneTwister, 2512);; Reset(GlobalRandomSource, 2512);;
TSTART := Runtime();; PROFILE := false;;

STATS := rec(cases := 0, r2 := 0, tight := 0, tightR2 := 0, tightR2nontriv := 0,
             posR2 := 0, posR2nontriv := 0, viol := 0, violR2 := 0, violR2nontriv := 0,
             omegaCases := 0, randCases := 0, permCases := 0, maxSlackR2 := -1000);;
FIRSTVIOL := [];;

PRESCACHE := [fail, fail, fail];;
FixedBasis := function(mats, n, p)
  local one, B, A, i;
  if n = 0 then return []; fi;
  one := IdentityMat(n, GF(p));
  B := List([1..n], i -> []);
  for A in mats do
    for i in [1..n] do Append(B[i], A[i] - one[i]); od;
  od;
  if Length(B[1]) = 0 then return one; fi;
  return NullspaceMat(B);
end;;

# dim H^1(V,M) via Fox calculus on a presentation in the generators gens:
# Z^1 = {(m_1..m_k) : f(rel) = 0 for all relators}, B^1 = M/M^V.
H1Dim := function(V, gens, mats, n, p)
  local pcgs, ro, wd, iw, rels, k, inv, one, zero, big, r, C, a, l, i, j, rk, z1, fix, rho;
  if n = 0 then return 0; fi;
  if not (IsIdenticalObj(PRESCACHE[1], V) and PRESCACHE[2] = gens) then
    # standard power-commutator presentation on the pcgs gens (short relators)
    pcgs := Pcgs(V);
    if AsList(pcgs) <> gens then ScreenFail("HARNESS: gens is not Pcgs(V)"); fi;
    k := Length(gens);
    ro := RelativeOrders(pcgs);
    wd := x -> Concatenation(List([1..k], t ->
            ListWithIdenticalEntries(ExponentsOfPcElement(pcgs, x)[t], t)));
    iw := w -> Reversed(-w);
    rels := [];
    for i in [1..k] do
      Add(rels, Concatenation(ListWithIdenticalEntries(ro[i], i), iw(wd(gens[i]^ro[i]))));
      for j in [1..i-1] do
        Add(rels, Concatenation([-j, i, j], iw(wd(gens[i]^gens[j]))));
      od;
    od;
    PRESCACHE := [V, gens, rels];
  fi;
  rels := PRESCACHE[3];
  k := Length(gens);
  inv := List(mats, A -> A^-1);
  one := IdentityMat(n, GF(p)); zero := NullMat(n, n, GF(p));
  big := List([1..k*n], i -> []);
  for r in rels do
    C := List([1..k], i -> zero);
    rho := one;
    for l in r do
      a := AbsInt(l);
      if l > 0 then
        C := List([1..k], i -> C[i]*mats[a]); C[a] := C[a] + one; rho := rho*mats[a];
      else
        C := List([1..k], i -> C[i]*inv[a]); C[a] := C[a] - inv[a]; rho := rho*inv[a];
      fi;
    od;
    if rho <> one then ScreenFail("HARNESS: matrices are not a representation"); fi;
    for i in [1..k] do for j in [1..n] do Append(big[(i-1)*n+j], C[i][j]); od; od;
  od;
  if Length(rels) = 0 then rk := 0; else rk := RankMat(big); fi;
  z1 := k*n - rk;
  fix := Length(FixedBasis(mats, n, p));
  return z1 - (n - fix);
end;;

SubAction := function(B, mats)
  return List(mats, function(A)
    local X, b, s;
    X := [];
    for b in B do
      s := SolutionMat(B, b*A);
      if s = fail then ScreenFail("HARNESS: subspace not invariant"); fi;
      Add(X, s);
    od;
    return X;
  end);
end;;

QuotAction := function(B, mats, n, p)
  local C, T, Ti, r;
  r := Length(B);
  if r = 0 then return mats; fi;
  C := BaseSteinitzVectors(IdentityMat(n, GF(p)), B).factorspace;
  T := Concatenation(B, C);
  Ti := T^-1;
  return List(mats, function(A)
    local X;
    X := T*A*Ti;
    if ForAny([1..r], i -> ForAny([r+1..n], j -> not IsZero(X[i][j]))) then
      ScreenFail("HARNESS: quotient by non-submodule");
    fi;
    return List(X{[r+1..n]}, row -> row{[r+1..n]});
  end);
end;;

Spin := function(vs, mats, n, p)
  local B, mb, queue, w, A;
  B := []; queue := ShallowCopy(vs);
  mb := MutableBasis(GF(p), [], Zero(vs[1]));
  while queue <> [] do
    w := Remove(queue);
    if not IsContainedInSpan(mb, w) then
      CloseMutableBasis(mb, w);
      Add(B, w);
      for A in mats do Add(queue, w*A); od;
    fi;
  od;
  return B;
end;;

RadNext := function(B, mats, n, p)
  local L;
  L := Concatenation(List(B, v -> List(mats, A -> v*A - v)));
  if L = [] then return []; fi;
  return BaseMat(L);
end;;

DualMats := mats -> List(mats, A -> TransposedMat(A^-1));;

FrattRank := function(H, p)
  return LogInt(Index(H, FrattiniSubgroup(H)), p);
end;;

# Core evaluation of the claim for one module.
EvalCase := function(tag, V, gens, d, mats, n, p)
  local S, r, h, ann, P, one, L, A, i, soc2, fV, fV2, Fm, bound, nontriv, slack;
  if n = 0 then return; fi;
  S := FixedBasis(mats, n, p); r := Length(S);
  if r = 0 then ScreenFail("HARNESS: p-group module with zero fixed points"); fi;
  h := H1Dim(V, gens, mats, n, p);
  if r = n then
    fV := 0;
  else
    one := IdentityMat(n, GF(p));
    ann := NullspaceMat(TransposedMat(S));
    P := TransposedMat(ann);
    L := List([1..n], i -> []);
    for A in mats do
      for i in [1..n] do Append(L[i], (A[i] - one[i])*P); od;
    od;
    soc2 := NullspaceMat(L);
    fV := Length(soc2) - r;
    # independent route: fixed points of the explicit factor module M/S
    Fm := QuotAction(S, mats, n, p);
    fV2 := Length(FixedBasis(Fm, n - r, p));
    if fV <> fV2 then ScreenFail(Concatenation("HARNESS: F^V mismatch ", tag)); fi;
  fi;
  nontriv := ForAny(mats, A -> A <> IdentityMat(n, GF(p)));
  STATS.cases := STATS.cases + 1;
  bound := r*d - h + OFFSET;
  slack := fV - (r*d - h);
  if fV > r*d then
    ScreenFail(Concatenation("companion bound dim F^V <= r*d violated at ", tag));
  fi;
  if r >= 2 then
    STATS.r2 := STATS.r2 + 1;
    if slack > STATS.maxSlackR2 then STATS.maxSlackR2 := slack; fi;
    if r*d - h > 0 then
      STATS.posR2 := STATS.posR2 + 1;
      if nontriv then STATS.posR2nontriv := STATS.posR2nontriv + 1; fi;
    fi;
  fi;
  if slack = 0 then
    STATS.tight := STATS.tight + 1;
    if r >= 2 then
      STATS.tightR2 := STATS.tightR2 + 1;
      if nontriv then STATS.tightR2nontriv := STATS.tightR2nontriv + 1; fi;
    fi;
  fi;
  if fV < bound then
    STATS.viol := STATS.viol + 1;
    if r >= 2 then
      STATS.violR2 := STATS.violR2 + 1;
      if nontriv then STATS.violR2nontriv := STATS.violR2nontriv + 1; fi;
    fi;
    if Length(FIRSTVIOL) < 5 then
      Add(FIRSTVIOL, [tag, IdGroup(V), rec(n := n, r := r, d := d, h := h, fV := fV)]);
    fi;
  fi;
end;;

# ---------- Part A: all V of order p^1..p^4, permutation/radical/random modules ----------
PART_A := function(p, e)
  local V, gens, d, R, mats, n, H, hom, pm, h, J, Js, k, Q, base, b, x, y, U, U2, sub,
        small, t, m1, m2, nm, i, id;
  for V in AllSmallGroups(p^e) do
    id := IdGroup(V);
    gens := AsList(Pcgs(V));
    d := FrattRank(V, p);
    # controls: trivial modules (h = d*n) and permutation modules (Shapiro: h = d(H))
    for n in [1..3] do
      mats := List(gens, g -> IdentityMat(n, GF(p)));
      if H1Dim(V, gens, mats, n, p) <> d*n then ScreenFail("CONTROL trivial H1"); fi;
      EvalCase(Concatenation("triv", String(id), "n", String(n)), V, gens, d, mats, n, p);
    od;
    base := [];
    for H in List(ConjugacyClassesSubgroups(V), Representative) do
      n := Index(V, H);
      if n > 27 and Size(H) > 1 then continue; fi;
      hom := FactorCosetAction(V, H);
      mats := List(gens, g -> PermutationMat(Image(hom, g), n, GF(p)));
      h := H1Dim(V, gens, mats, n, p);
      if h <> FrattRank(H, p) then
        ScreenFail(Concatenation("CONTROL Shapiro H1 perm module ", String(id)));
      fi;
      STATS.permCases := STATS.permCases + 1;
      EvalCase(Concatenation("perm", String(id), "H", String(Size(H))), V, gens, d, mats, n, p);
      EvalCase(Concatenation("dualperm", String(id)), V, gens, d, DualMats(mats), n, p);
      if n <= 12 then Add(base, mats); fi;
      if Size(H) = 1 then R := mats; fi;
    od;
    # radical series of the regular module: J^k and R/J^k (and duals)
    n := Size(V);
    J := IdentityMat(n, GF(p));
    Js := [];
    while Length(J) > 0 do
      J := RadNext(J, R, n, p);
      if Length(J) > 0 then Add(Js, J); fi;
    od;
    for J in Js do
      if Length(J) <= 12 then
        sub := SubAction(J, R);
        EvalCase(Concatenation("rad", String(id)), V, gens, d, sub, Length(J), p);
      fi;
      if n - Length(J) > 12 then continue; fi;
      Q := QuotAction(J, R, n, p);
      EvalCase(Concatenation("R/rad", String(id)), V, gens, d, Q, n - Length(J), p);
      EvalCase(Concatenation("dualR/rad", String(id)), V, gens, d, DualMats(Q), n - Length(J), p);
      Add(base, Q);
    od;
    # random cyclic subquotients of dimension <= 6
    small := [];
    for b in base do
      nm := Length(b[1]);
      for t in [1..8] do
        x := Random(GF(p)^nm);
        if IsZero(x) then continue; fi;
        U := Spin([x], b, nm, p);
        mats := SubAction(U, b);
        if Length(U) <= 6 then
          EvalCase(Concatenation("cyc", String(id)), V, gens, d, mats, Length(U), p);
          STATS.randCases := STATS.randCases + 1;
          Add(small, mats);
        fi;
        y := Random(GF(p)^Length(U));
        if IsZero(y) then continue; fi;
        U2 := Spin([y], mats, Length(U), p);
        if Length(U2) < Length(U) and Length(U) - Length(U2) <= 6 then
          Q := QuotAction(U2, mats, Length(U), p);
          EvalCase(Concatenation("cycquot", String(id)), V, gens, d, Q, Length(U) - Length(U2), p);
          EvalCase(Concatenation("dualcycquot", String(id)), V, gens, d, DualMats(Q), Length(U) - Length(U2), p);
          STATS.randCases := STATS.randCases + 2;
          Add(small, Q);
        fi;
      od;
    od;
    # random decomposable modules: direct sums of two small ones (dim <= 6)
    for t in [1..Minimum(40, Length(small)^2)] do
      m1 := Random(small); m2 := Random(small);
      if Length(m1[1]) + Length(m2[1]) <= 6 then
        mats := List([1..Length(gens)], i -> DirectSumMat(m1[i], m2[i]));
        EvalCase(Concatenation("sum", String(id)), V, gens, d, mats, Length(mats[1]), p);
        STATS.randCases := STATS.randCases + 1;
      fi;
    od;
    if PROFILE then Print("  V=", id, " t=", Runtime() - TSTART, "\n"); fi;
  od;
end;;

# ---------- Part B: M = Omega_1(Z(N)) as a module for V = G/N, |V| = p^1..p^4 ----------
PART_B := function(p, m)
  local G, N, M, pM, hom, Q, gens, mats, d, n, g;
  for G in AllSmallGroups(p^m) do
    for N in NormalSubgroups(G) do
      if Size(N) = 1 or Size(N) = Size(G) or Index(G, N) > p^4 then continue; fi;
      M := Omega(Center(N), p, 1);
      pM := Pcgs(M);
      n := Length(pM);
      if n = 0 then continue; fi;
      hom := NaturalHomomorphismByNormalSubgroup(G, N);
      Q := Image(hom);
      if not IsPcGroup(Q) then Q := Image(IsomorphismPcGroup(Q)); ScreenFail("HARNESS: non-pc quotient"); fi;
      gens := AsList(Pcgs(Q));
      d := FrattRank(Q, p);
      mats := List(gens, function(q)
        g := PreImagesRepresentative(hom, q);
        return List(pM, x -> List(ExponentsOfPcElement(pM, x^g), e -> e*One(GF(p))));
      end);
      STATS.omegaCases := STATS.omegaCases + 1;
      EvalCase(Concatenation("Omega1Z(N) G=", String(IdGroup(G)), " |N|=", String(Size(N))),
               Q, gens, d, mats, n, p);
    od;
  od;
end;;

for p in [2, 3] do
  for e in [1..4] do PART_A(p, e); od;
  Print("Part A p=", p, " done; cases=", STATS.cases, " time=", Runtime() - TSTART, "\n");
od;
for p in [2, 3] do
  for m in [2..5] do PART_B(p, m); od;
  Print("Part B p=", p, " done; cases=", STATS.cases, " time=", Runtime() - TSTART, "\n");
od;
if Runtime() - TSTART < 400000 then
  PART_B(2, 6);
  Print("Part B 2^6 done; cases=", STATS.cases, " time=", Runtime() - TSTART, "\n");
fi;

Print("CLAIM tested: ", CLAIMNAME, "  OFFSET=", OFFSET, "\n");
Print("STATS: ", STATS, "\n");
if STATS.viol > 0 then
  Print("First violations: ", FIRSTVIOL, "\n");
  ScreenFail(Concatenation("claim violated in ", String(STATS.viol), " cases (r>=2: ",
             String(STATS.violR2), ", r>=2 nontrivial: ", String(STATS.violR2nontriv), ")"));
fi;
if STATS.r2 < 50 or STATS.posR2nontriv < 10 or STATS.tightR2nontriv < 5 then
  ScreenFail("HARNESS: too few biting cases with r>=2");
fi;
ScreenPass();
