Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Independent screen for claim Lp5c.
# Claim parameters (the mutant file differs ONLY in this block).
CLAIM_BOUND := 128;          # theorem applies when |P| >= CLAIM_BOUND
CLAIM_PRIME := 2;            # theorem: p = CLAIM_PRIME
CLAIM_INCREASE := 5;         # census: a(Aut(A)) = a(P) + CLAIM_INCREASE for the listed groups
CLAIM_LIST := [[256,328],[256,330],[512,871],[512,1714]];
CLAIM_CENSUS_ORDERS := [128,256,512,729,2187];

# ---------------------------------------------------------------- helpers
LpOmega1Ab := function(Z, p)
  return Subgroup(Z, Concatenation([One(Z)],
    List(IndependentGeneratorsOfAbelianGroup(Z), g -> g^(Order(g)/p))));
end;

# Brute force a(G) (used only to validate LpRank on small groups).
LpRankBrute := function(G)
  local p, best, dfs;
  if Size(G) = 1 then return 0; fi;
  p := PrimePGroup(G); best := 0;
  dfs := function(E)
    local C, E2, r, cls, np, bound, done, x, cl;
    repeat
      C := Centralizer(G, E);
      E2 := LpOmega1Ab(Center(C), p);
      if Size(E2) = Size(E) then break; fi;
      E := E2;
    until false;
    r := LogInt(Size(E), p);
    if r > best then best := r; fi;
    cls := Filtered(ConjugacyClasses(C), cl -> Order(Representative(cl)) = p);
    np := 1 + Sum(cls, Size);
    bound := r + LogInt(np / Size(E), p);
    if bound <= best then return; fi;
    done := [];
    for cl in cls do
      x := Representative(cl);
      if not x in E and not ForAny(done, D -> x in D) then
        Add(done, ClosureGroup(E, x)); dfs(done[Length(done)]);
      fi;
    od;
  end;
  dfs(TrivialSubgroup(G));
  return best;
end;

# A maximal normal elementary abelian subgroup.
LpMaxNormalElAb := function(G)
  local p, N, C, hom, Zq, z, x, grew;
  p := PrimePGroup(G);
  N := LpOmega1Ab(Center(G), p);
  repeat
    grew := false;
    C := Centralizer(G, N);
    hom := NaturalHomomorphismByNormalSubgroup(G, N);
    Zq := Intersection(Center(Image(hom)), Image(hom, C));
    for z in Elements(LpOmega1Ab(Zq, p)) do
      x := PreImagesRepresentative(hom, z);
      if x <> One(G) and x^p = One(G) then N := ClosureGroup(N, x); grew := true; break; fi;
    od;
  until not grew;
  return N;
end;

# Exact a(G): with N normal el. ab., every el. ab. F is X x (F cap N) with X a complement
# to N in H = FN and F cap N <= C_N(H) = N cap Z(H); conversely X*C_N(H) is el. ab.
LpRank := function(G)
  local p, N, hom, Q, data, cc, Fb, H, x;
  if Size(G) = 1 then return 0; fi;
  p := PrimePGroup(G);
  N := LpMaxNormalElAb(G);
  hom := NaturalHomomorphismByNormalSubgroup(G, N);
  Q := Image(hom);
  data := [];
  for cc in ConjugacyClassesSubgroups(Q) do
    Fb := Representative(cc);
    if IsElementaryAbelian(Fb) then
      H := PreImage(hom, Fb);
      Add(data, [LogInt(Size(Fb), p) + LogInt(Size(Intersection(N, Center(H))), p), H]);
    fi;
  od;
  SortBy(data, x -> -x[1]);
  for x in data do
    if Length(ComplementClassesRepresentatives(x[2], N)) > 0 then return x[1]; fi;
  od;
  ScreenFail("LpRank internal");
end;

LpHasElAbNormalCyclicQuot := function(P)
  return ForAny(NormalSubgroups(P), N -> IsElementaryAbelian(N) and IsCyclic(P/N));
end;

LpNoAbelianDirectFactor := function(P)
  return not ForAny(DirectFactorsOfGroup(P), F -> Size(F) > 1 and IsAbelian(F));
end;

LpAutIsPGroup := function(P)
  local s;
  s := Size(AutomorphismGroup(P));
  return IsPrimePowerInt(s) and SmallestRootInt(s) = PrimePGroup(P);
end;

# Returns fail if P does not satisfy the base hypotheses (class>=3, no abelian direct
# factor, Aut p-group, a(A)=a(P)); otherwise record with ranks.
LpEquality := function(P, needE)
  local A, aP, aA;
  if NilpotencyClassOfGroup(P) < 3 then return fail; fi;
  if needE and not LpHasElAbNormalCyclicQuot(P) then return fail; fi;
  if not LpAutIsPGroup(P) then return fail; fi;
  if not LpNoAbelianDirectFactor(P) then return fail; fi;
  A := AutSucc(P);
  if IsIdenticalObj(A, P) then ScreenFail("AutSucc returned input"); fi;
  aP := LpRank(P); aA := LpRank(A);
  if aA <> aP then return fail; fi;
  return rec(P := P, A := A, aP := aP);
end;

T0 := Runtime();
Tick := function(msg) Print(msg, "  [", Int((Runtime()-T0)/1000), "s]\n"); end;

# ---------------------------------------------------------------- 0. validate LpRank
for n in [16, 32, 64, 81] do
  for G in AllSmallGroups(n) do
    if LpRank(G) <> LpRankBrute(G) then ScreenFail(Concatenation("rank validation ", String(IdGroup(G)))); fi;
  od;
od;
if LpRank(SmallGroup(8,3)) <> 2 or LpRank(SmallGroup(8,4)) <> 1 or LpRank(ElementaryAbelianGroup(32)) <> 5
   or LpRank(SmallGroup(16,14)) <> 4 or LpRank(DirectProduct(SmallGroup(8,3), SmallGroup(8,3))) <> 4 then
  ScreenFail("rank known values");
fi;
Tick("rank routine validated");

# ---------------------------------------------------------------- 1. the four listed groups
for id in CLAIM_LIST do
  P := SmallGroup(id);
  r := LpEquality(P, false);
  if r = fail then ScreenFail(Concatenation("listed group not a one-step equality group ", String(id))); fi;
  B := AutSucc(r.A);
  aB := LpRank(B);
  Print(id, ": a(P)=a(A)=", r.aP, " |A|=", Size(r.A), " |Aut A|=", Size(B), " a(Aut A)=", aB,
        " E-hyp=", LpHasElAbNormalCyclicQuot(P), "\n");
  if aB = r.aP then ScreenFail(Concatenation("periodic witness ", String(id))); fi;
  if aB <> r.aP + CLAIM_INCREASE then
    ScreenFail(Concatenation("second-step increase wrong for ", String(id), ": ", String(aB - r.aP)));
  fi;
  if LpHasElAbNormalCyclicQuot(P) and Size(P) >= CLAIM_BOUND then
    if PrimePGroup(P) <> CLAIM_PRIME or not aB > r.aP then ScreenFail(Concatenation("theorem fails on ", String(id))); fi;
  fi;
od;
if Number(CLAIM_LIST, id -> LpHasElAbNormalCyclicQuot(SmallGroup(id))) = 0 then
  ScreenFail("no listed group meets the cyclic-quotient hypothesis (screen would not bite)");
fi;
Tick("listed groups checked");

# ---------------------------------------------------------------- 2. theorem census (with E hypothesis)
# Every P with |P| >= bound satisfying all hypotheses must have p = CLAIM_PRIME and
# a(Aut A) > a(P); if its order is a census order it must be listed.
CheckTheorem := function(n, ids)
  local k, P, r, aB, found;
  found := [];
  for k in ids do
    P := SmallGroup(n, k);
    r := LpEquality(P, true);
    if r <> fail then
      Add(found, k);
      if n >= CLAIM_BOUND then
        if PrimePGroup(P) <> CLAIM_PRIME then ScreenFail(Concatenation("theorem: odd prime example ", String([n,k]))); fi;
        aB := LpRank(AutSucc(r.A));
        if not aB > r.aP then ScreenFail(Concatenation("theorem: rank not increased ", String([n,k]))); fi;
        if aB <> r.aP + CLAIM_INCREASE then ScreenFail(Concatenation("increase mismatch ", String([n,k]))); fi;
        if n in CLAIM_CENSUS_ORDERS and not [n,k] in CLAIM_LIST then
          ScreenFail(Concatenation("unlisted equality group ", String([n,k])));
        fi;
      fi;
    fi;
  od;
  # completeness inside the window: listed groups with the E hypothesis must be found
  for k in ids do
    if [n,k] in CLAIM_LIST and LpHasElAbNormalCyclicQuot(SmallGroup(n,k)) and not k in found then
      ScreenFail(Concatenation("listed group missed ", String([n,k])));
    fi;
  od;
  Tick(Concatenation("theorem census ", String(n), " ", String([ids[1], ids[Length(ids)]]), " found ", String(found)));
end;

CheckTheorem(128, [1..NrSmallGroups(128)]);
CheckTheorem(243, [1..NrSmallGroups(243)]);
CheckTheorem(625, [1..NrSmallGroups(625)]);
CheckTheorem(729, [1..NrSmallGroups(729)]);
CheckTheorem(3125, [1..NrSmallGroups(3125)]);
CheckTheorem(256, [300..400]);
CheckTheorem(512, [850..900]);
CheckTheorem(512, [1700..1730]);
CheckTheorem(2187, [1, 41 .. 9281]);

# ---------------------------------------------------------------- 3. general census windows (no E hypothesis)
CheckGeneral := function(n, ids)
  local k, found, expect;
  found := Filtered(ids, k -> LpEquality(SmallGroup(n, k), false) <> fail);
  expect := Filtered(ids, k -> [n,k] in CLAIM_LIST);
  if n in CLAIM_CENSUS_ORDERS and found <> expect then
    ScreenFail(Concatenation("general census ", String(n), " found ", String(found), " expected ", String(expect)));
  fi;
  Tick(Concatenation("general census ", String(n), " ", String([ids[1], ids[Length(ids)]]), " found ", String(found)));
end;

CheckGeneral(256, [320..340]);
CheckGeneral(512, [866..876]);
CheckGeneral(512, [1710..1718]);
CheckGeneral(128, [1, 17 .. 2321]);

ScreenPass();
