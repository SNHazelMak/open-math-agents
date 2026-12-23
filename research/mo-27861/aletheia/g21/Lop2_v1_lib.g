# Verifier library for Lop2 (independent of the author's code).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();

VFail := function(s) Print("VIOLATION ", s, "\n"); end;

# Exact p-rank (max dimension of elementary abelian subgroup) of a p-group G,
# with early stop once 'target' is reached.  Recursion over centralizers:
# state C = C_G(E), E <= Omega_1 Z(C); any larger elementary abelian subgroup
# containing Omega_1 Z(C) contains some order-p element x of C outside it, and
# conjugation by C fixes Omega_1 Z(C), so class representatives suffice.
VRank := function(G, p, target)
  local best, recur;
  best := 0;
  recur := function(C)
    local Z, e, cl, x;
    if best >= target then return; fi;
    Z := Omega(Centre(C), p, 1);
    e := LogInt(Size(Z), p);
    if e > best then best := e; fi;
    if LogInt(Size(C), p) <= best then return; fi;
    for cl in ConjugacyClasses(C) do
      x := Representative(cl);
      if Order(x) = p and not x in Z then
        recur(Centralizer(C, x));
        if best >= target then return; fi;
      fi;
    od;
  end;
  recur(G);
  return best;
end;

# Brute-force p-rank through all subgroups (for cross-checking VRank on tiny groups).
VRankBrute := function(G, p)
  local best, c;
  best := 0;
  for c in ConjugacyClassesSubgroups(G) do
    if IsElementaryAbelian(Representative(c)) then
      best := Maximum(best, LogInt(Size(Representative(c)), p));
    fi;
  od;
  return best;
end;

VHasCyclicOverEA := function(P, p)
  local N;
  for N in NormalSubgroups(P) do
    if N <> P and IsElementaryAbelian(N) and IsCyclic(P/N) then return true; fi;
  od;
  return false;
end;

# Check the claim's local assertions for P with Aut(P) of odd order.
VCheckGroup := function(P, p, label, stats)
  local A, T, d, c, a, aA, F, S, K, r, k, reg, delta, cond;
  A := AutomorphismGroup(P);
  if Size(A) mod 2 = 0 then return; fi;
  stats.odd := stats.odd + 1;
  if IsAbelian(P) then VFail(Concatenation(label, " abelian with odd Aut")); fi;
  F := FrattiniSubgroup(P); S := Omega(Centre(P), p, 1);
  if not IsSubgroup(F, S) then VFail(Concatenation(label, " S not in Phi")); fi;
  if VHasCyclicOverEA(P, p) then VFail(Concatenation(label, " normal EA with cyclic quotient")); fi;
  d := RankPGroup(P); c := NilpotencyClassOfGroup(P);
  r := LogInt(Size(S), p);
  K := Omega(Centre(F), p, 1); k := LogInt(Size(K), p);
  if c = 2 and r < 2 then VFail(Concatenation(label, " class two with cyclic centre")); fi;
  a := VRank(P, p, infinity);
  if a + 2 > LogInt(Size(P), p) then VFail(Concatenation(label, " EA of index <= p")); fi;
  if c = 2 and a > d + r then VFail(Concatenation(label, " a > d+r")); fi;
  if IsSolvableGroup(A) then T := Image(IsomorphismPcGroup(A));
  else T := Image(IsomorphismPermGroup(A)); fi;
  # aA computed exactly up to a+1 (stop once growth witnessed).
  aA := VRank(T, p, a + 1);
  if IsPGroup(T) and c = 2 and aA < Minimum(d*r, a+1) then
    VFail(Concatenation(label, " shifts rank"));
  fi;
  reg := IsRegularPGroup(P);
  cond := ForAll(K, kk -> ForAll(P, x -> (kk*x)^p = x^p));
  if (c < p or reg or cond) and aA <= a then VFail(Concatenation(label, " no strict growth")); fi;
  if c = p and aA < a then VFail(Concatenation(label, " class p drop")); fi;
  if aA < a then
    stats.drops := stats.drops + 1;
    delta := a - aA;
    Print("DROP ", label, " a=", a, " aA=", aA, " c=", c, " d=", d, " r=", r, " k=", k, "\n");
    if c < p + 1 then VFail(Concatenation(label, " drop with small class")); fi;
    if k < r + delta*(p^d - 1) then VFail(Concatenation(label, " drop k bound")); fi;
    if aA < (1 - p^(-d))*a then VFail(Concatenation(label, " fractional")); fi;
  fi;
  Print("CASE ", label, " d=", d, " c=", c, " r=", r, " k=", k, " reg=", reg, " cond=", cond, " a=", a, " aA>=", aA, "\n");
  if aA > a then stats.grow := stats.grow + 1; else stats.flat := stats.flat + 1; fi;
  if c < p then stats.small := stats.small + 1; fi;
  if cond and c >= p then stats.condhigh := stats.condhigh + 1; fi;
end;

VRun := function(p, n, lo, hi)
  local stats, i;
  stats := rec(odd := 0, drops := 0, grow := 0, flat := 0, small := 0, condhigh := 0);
  for i in [lo..hi] do
    VCheckGroup(SmallGroup(p^n, i), p, String([p^n, i]), stats);
  od;
  Print("TOTAL ", [p, n, lo, hi], " ", stats, " runtime=", Runtime(), "\n");
end;
