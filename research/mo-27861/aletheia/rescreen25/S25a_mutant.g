Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# MUTANT: demand a(Q) >= a(P)+1 for EVERY nonabelian P (strictness without the abelian-direct-factor hypothesis).
MUTANT_SHIFT := 1;

# S25a screen.  CLAIM: for every nonabelian finite p-group P, with a(X) = max rank of an
# elementary abelian subgroup of X and Q a Sylow p-subgroup of Aut(P):  a(Q) >= a(P),
# and a(Q) > a(P) when P has a nontrivial abelian direct factor.
# MUTANT_SHIFT = 0 is the real claim. (The mutant file sets MUTANT_SHIFT := 1, i.e. it
# demands a(Q) >= a(P)+1 for EVERY nonabelian P, dropping the direct-factor hypothesis.)

if not IsBound(MUTANT_SHIFT) then MUTANT_SHIFT := 0; fi;

S25Log := function(n, p) local k; k := 0; while n > 1 do n := n/p; k := k+1; od; return k; end;

S25Om1Center := function(G, p)
  local Z; Z := Center(G);
  if Size(Z) = 1 then return Z; fi;
  return Subgroup(G, List(MinimalGeneratingSet(Z), z -> z^(Order(z)/p)));
end;

# Exact max rank of elementary abelian subgroup (search stops once rank >= cap).
# Every maximal elementary abelian subgroup contains Omega_1(Z(G)); extensions of E
# lie in C_G(E), and it suffices to extend by C_G(E)-class representatives.
S25ExactRank := function(G, p, cap)
  local best, seen, dfs;
  best := 0; seen := [];
  dfs := function(E)
    local C, r, cls, x, k, E2;
    r := S25Log(Size(E), p);
    if r > best then best := r; fi;
    if best >= cap then return; fi;
    C := Centralizer(G, E);
    if r + S25Log(Size(C)/Size(E), p) <= best then return; fi;
    for cls in ConjugacyClasses(C) do
      x := Representative(cls);
      if Order(x) = p and not x in E then
        E2 := ClosureGroup(E, x);
        k := Set(AsList(E2));
        if not k in seen then AddSet(seen, k); dfs(E2); fi;
        if best >= cap then return; fi;
      fi;
    od;
  end;
  dfs(S25Om1Center(G, p));
  return best;
end;

# Cheap randomized lower bound (each output is the rank of an actual elementary
# abelian subgroup, verified below before it is trusted).
S25Greedy := function(Q, p, tries)
  local best, t, E, C, E2, x, i, grew, bestE;
  best := 0; bestE := TrivialSubgroup(Q);
  for t in [1..tries] do
    E := S25Om1Center(Q, p);
    repeat
      C := Centralizer(Q, E);
      E2 := S25Om1Center(C, p);
      if Size(E2) = Size(E) then
        x := fail;
        for i in [1..80] do
          x := Random(C);
          if x <> One(C) then x := x^(Order(x)/p); if not x in E then break; fi; fi;
          x := fail;
        od;
        if x <> fail then E2 := ClosureGroup(E, x); fi;
      fi;
      grew := Size(E2) > Size(E);
      E := E2;
    until not grew;
    if S25Log(Size(E), p) > best then best := S25Log(Size(E), p); bestE := E; fi;
  od;
  if not (IsAbelian(bestE) and ForAll(GeneratorsOfGroup(bestE), g -> g^p = One(Q))) then
    ScreenFail("greedy produced non-elementary-abelian subgroup");
  fi;
  return best;
end;

S25HasAbFactor := function(G)
  return ForAny(DirectFactorsOfGroup(G), F -> Size(F) > 1 and IsAbelian(F));
end;

# ---------- known-answer controls ----------
# a(D8 x C2)=3, a(Q8)=1, a(C3^4)=4, a(extraspecial 3^{1+2}_+ x C3)=3, a(C2^3 x Q8)=4
if S25ExactRank(SmallGroup(16,11), 2, 100) <> 3 then ScreenFail("control a(D8xC2)"); fi;
if S25ExactRank(SmallGroup(8,4), 2, 100) <> 1 then ScreenFail("control a(Q8)"); fi;
if S25ExactRank(SmallGroup(81,15), 3, 100) <> 4 then ScreenFail("control a(C3^4)"); fi;
if S25ExactRank(DirectProduct(SmallGroup(27,3), CyclicGroup(3)), 3, 100) <> 3 then ScreenFail("control a(3^{1+2}xC3)"); fi;
if S25ExactRank(DirectProduct(SmallGroup(8,4), ElementaryAbelianGroup(8)), 2, 100) <> 4 then ScreenFail("control a(Q8xC2^3)"); fi;
# a(D8)=2 and Aut(D8)=D8 : equality case at order 8
if S25ExactRank(AutSucc(SmallGroup(8,3)), 2, 100) <> 2 then ScreenFail("control a(Aut D8)"); fi;
if not S25HasAbFactor(SmallGroup(16,11)) or S25HasAbFactor(SmallGroup(16,7)) then ScreenFail("control direct factor"); fi;
Print("CONTROLS OK\n");

# ---------- main screen ----------
stats := rec(r1 := 0, r2 := 0, ab := 0, eqcases := 0, tested := 0);
t0 := Runtime();
budget := 11*60*1000;   # ms, so the whole file stays well under 15 min
orders := [[16,infinity],[32,infinity],[64,infinity],[81,infinity],[243,infinity],[625,infinity],[729,infinity]];
skipped729 := 0;

for pr in orders do
  n := pr[1]; p := Factors(n)[1];
  cnt := rec(r1 := 0, r2 := 0);
  for i in [1..NumberSmallGroups(n)] do
    if n = 729 and Runtime() - t0 > budget then skipped729 := skipped729 + 1; continue; fi;
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    aP := S25ExactRank(G, p, infinity);
    r := S25Log(Size(S25Om1Center(G, p)), p);
    hasAb := S25HasAbFactor(G);
    if hasAb and IsSubgroup(FrattiniSubgroup(G), Center(G)) then
      ScreenFail(Concatenation("abelian direct factor but Z <= Phi ", String([n,i])));
    fi;
    target := aP + MUTANT_SHIFT;
    if hasAb then target := Maximum(target, aP + 1); stats.ab := stats.ab + 1; fi;
    A := AutSucc(G);
    if Size(A) mod (Size(G)/Size(Center(G))) <> 0 then ScreenFail("Inn does not embed"); fi;
    Q := SylowSubgroup(A, p);
    Q := Image(IsomorphismPcGroup(Q));
    aQ := S25Greedy(Q, p, 4);
    if aQ < target then aQ := S25ExactRank(Q, p, target); fi;
    if aQ < target then
      ScreenFail(Concatenation("[n,i]=", String([n,i]), " a(P)=", String(aP),
        " hasAbFactor=", String(hasAb), " a(Q)=", String(aQ), " < required ", String(target)));
    fi;
    if r = 1 then cnt.r1 := cnt.r1 + 1; else cnt.r2 := cnt.r2 + 1; fi;
    stats.tested := stats.tested + 1;
  od;
  stats.r1 := stats.r1 + cnt.r1; stats.r2 := stats.r2 + cnt.r2;
  Print("order ", n, ": tested r=1: ", cnt.r1, "  r>=2: ", cnt.r2, "  (time ", Int((Runtime()-t0)/1000), "s)\n");
od;
Print("order 729 groups skipped for time: ", skipped729, "\n");
Print("TOTAL tested ", stats.tested, "  r=1: ", stats.r1, "  r>=2: ", stats.r2,
      "  with abelian direct factor (strict tested): ", stats.ab, "\n");

# Anti-vacuity: the strictness hypothesis must genuinely bite, i.e. some nonabelian P
# WITHOUT abelian direct factor has a(Q) = a(P) exactly (so strictness is not automatic).
for id in [[81,6],[81,7],[625,6]] do
  G := SmallGroup(id[1], id[2]); p := Factors(id[1])[1];
  aP := S25ExactRank(G, p, infinity);
  Q := Image(IsomorphismPcGroup(SylowSubgroup(AutSucc(G), p)));
  aQ := S25ExactRank(Q, p, infinity);
  Print("bite check ", id, " a(P)=", aP, " a(Q)=", aQ, " abfactor=", S25HasAbFactor(G), "\n");
  if not S25HasAbFactor(G) and aQ = aP then stats.eqcases := stats.eqcases + 1; fi;
od;
if stats.eqcases = 0 then ScreenFail("vacuity: no equality case found, hypothesis does not bite"); fi;
if stats.r1 = 0 or stats.r2 = 0 or stats.ab = 0 then ScreenFail("vacuity: empty class"); fi;
ScreenPass();
