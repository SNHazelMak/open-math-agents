Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# O7: for every finite G with |G| <= 511 and every integer n >= 1,
# Aut^n(G) iso G implies Aut(G) iso G.
# EXPECT_AUT_ISO = true is that conclusion. The mutant sets it false
# (swapped conclusion: the same hypothesis implies Aut(G) not iso G).
EXPECT_AUT_ISO := true;
ORDER_BOUND := 511;

# "fixed" Aut iso G; "bad" some n>=2 returns but Aut is not iso G;
# "clear" no return within depth and cap; "open" left the cap.
TowerClass := function(G, depth, cap)
  local startSize, startId, H, n, sz, nxt, id;
  startSize := Size(G);
  startId := IdGroup(G);
  H := G;
  for n in [1..depth] do
    sz := Size(AutomorphismGroup(H));
    if sz > cap then
      return "open";
    fi;
    nxt := AutSucc(H);
    if Size(nxt) <> sz then
      ScreenFail("AutSucc size disagrees with AutomorphismGroup");
    fi;
    if Size(nxt) = startSize then
      if IdGroupsAvailable(startSize) then
        id := IdGroup(nxt);
        if id = startId then
          if n = 1 then
            return "fixed";
          fi;
          return "bad";
        fi;
      elif IsomorphismGroups(nxt, G) <> fail then
        if n = 1 then
          return "fixed";
        fi;
        return "bad";
      fi;
    fi;
    H := nxt;
  od;
  return "clear";
end;

TrivModule := function(G, d)
  return GModuleByMats(List(Pcgs(G), x -> IdentityMat(d, GF(2))), GF(2));
end;

# Orbits of compatible pairs on central extensions of Q by trivial C2.
OrbitCensus := function(Q)
  local M, exts, A, B, D, P, reps, c, p;
  M := TrivModule(Q, 1);
  exts := Extensions(Q, M);
  A := AutomorphismGroup(Q);
  B := GL(1, 2);
  D := DirectProduct(A, B);
  P := CompatiblePairs(Q, M, D);
  reps := ExtensionRepresentatives(Q, M, P);
  if Length(reps) < 1 then
    ScreenFail("central extension orbit count is 0");
  fi;
  if Length(reps) > Length(exts) then
    ScreenFail("orbits exceed cohomology classes");
  fi;
  c := Length(exts);
  p := 1;
  while p < c do
    p := p * 2;
  od;
  if p <> c then
    ScreenFail("H^2 order is not a 2-power");
  fi;
  if ForAny(reps, H -> Size(H) <> 2 * Size(Q)) then
    ScreenFail("extension order is not 2|Q|");
  fi;
  if ForAny(reps, H -> Size(Center(H)) < 2) then
    ScreenFail("central extension has trivial center");
  fi;
  return [Length(reps), c, reps];
end;

# Edge H -> Aut(H) from a 2-group of order >=512 into order <=256.
# A periodicity-compatible edge would put that image on a cycle of length >1.
ExamineIncoming := function(H)
  local sz, A, sz2, A2, n, K, szk, Kn;
  if not IsPGroup(H) or Size(H) < 512 then
    ScreenFail("incoming source is not a large 2-group");
  fi;
  sz := Size(AutomorphismGroup(H));
  if sz > 256 then
    return false;
  fi;
  A := AutSucc(H);
  if Size(A) <> sz or Size(A) > 256 then
    ScreenFail("incoming image is not in order <=256");
  fi;
  sz2 := Size(AutomorphismGroup(A));
  if sz2 = Size(H) and sz2 <= 10^6 then
    A2 := AutSucc(A);
    if IsomorphismGroups(A2, H) <> fail then
      ScreenFail("period-2 incoming 2-group edge");
    fi;
  fi;
  K := A;
  for n in [1..3] do
    szk := Size(AutomorphismGroup(K));
    if szk > 10^6 then
      break;
    fi;
    Kn := AutSucc(K);
    if Size(Kn) = Size(H) and IsomorphismGroups(Kn, H) <> fail then
      ScreenFail("incoming edge closes a cycle through order <=511");
    fi;
    if Size(Kn) = Size(A) and IsomorphismGroups(Kn, A) <> fail then
      if n = 1 then
        break;
      fi;
      ScreenFail("Aut-image of order <=511 has period >1");
    fi;
    K := Kn;
  od;
  return true;
end;

# Component assignment only, so these stay global inside the helpers below.
S := rec(
  checked := 0,
  fixedN := 0,
  nonfixedN := 0,
  sameOrder := 0,
  incomingN := 0,
  orbitN := 0,
  d8fixed := false,
  tested511 := false,
  fixedId := fail
);

Note := function(G, kind)
  if kind = "bad" then
    ScreenFail(Concatenation("counterexample ", String(IdGroup(G))));
  fi;
  S.checked := S.checked + 1;
  if kind = "fixed" then
    S.fixedN := S.fixedN + 1;
    if S.fixedId = fail then
      S.fixedId := IdGroup(G);
    fi;
    if IdGroup(G) = [8, 3] then
      S.d8fixed := true;
    fi;
  else
    S.nonfixedN := S.nonfixedN + 1;
    if Size(AutomorphismGroup(G)) = Size(G) then
      S.sameOrder := S.sameOrder + 1;
    fi;
  fi;
end;

# Depth-1 classification, plus Aut^2 when |Aut(G)|=|G| but Aut(G) not iso G.
# That is the period-2 case inside the claim bound. cap must be >= |G|.
CheckLarge := function(G, cap)
  local kind, A, sz2, A2;
  kind := TowerClass(G, 1, cap);
  if kind <> "clear" then
    return kind;
  fi;
  if Size(AutomorphismGroup(G)) <> Size(G) then
    return "clear";
  fi;
  A := AutSucc(G);
  sz2 := Size(AutomorphismGroup(A));
  if sz2 <> Size(G) then
    return "clear";
  fi;
  A2 := AutSucc(A);
  if IdGroupsAvailable(Size(G)) and IdGroup(A2) = IdGroup(G) then
    return "bad";
  fi;
  if IsomorphismGroups(A2, G) <> fail then
    return "bad";
  fi;
  return "clear";
end;

RunOrders := function(orders, depth, cap)
  local o, G, t, kind;
  for o in orders do
    if o > ORDER_BOUND then
      ScreenFail("enumerated past the claim bound");
    fi;
    t := Runtime();
    for G in AllSmallGroups(o) do
      if depth <= 1 then
        kind := CheckLarge(G, cap);
      else
        kind := TowerClass(G, depth, cap);
      fi;
      Note(G, kind);
    od;
    Print("order ", o, " n ", NrSmallGroups(o), " fixed ", S.fixedN,
          " ms ", Runtime() - t, "\n");
  od;
end;

k := TowerClass(SmallGroup(8, 3), 3, 4096);;
if k <> "fixed" then ScreenFail("D8 should be a fixed point"); fi;
k := TowerClass(SmallGroup(8, 1), 3, 4096);;
if k <> "clear" then ScreenFail("C8 tower should not return"); fi;
k := TowerClass(SmallGroup(4, 2), 3, 4096);;
if k = "fixed" or k = "bad" then ScreenFail("C2^2 is not periodic"); fi;
k := TowerClass(SmallGroup(64, 31), 2, 4096);;
if k = "fixed" or k = "bad" then ScreenFail("P4=SmallGroup(64,31) is not periodic"); fi;

cen := OrbitCensus(SmallGroup(4, 2));;
if cen[1] <> 4 or cen[2] <> 8 then
  ScreenFail("orbit census disagrees with GAP manual on C2^2");
fi;

RunOrders([1..48], 3, 4096);
RunOrders([64, 81, 96, 125, 243, 343], 1, 512);

t := Runtime();;
for G in AllSmallGroups(128) do
  kind := CheckLarge(G, 512);
  Note(G, kind);
od;
Print("order 128 n ", NrSmallGroups(128), " ms ", Runtime() - t, "\n");

ids256 := Set(Concatenation(List([0..99], i -> 1 + i * 560), [1, 2, 537, 26961]));;
t := Runtime();;
for i in ids256 do
  if i > NrSmallGroups(256) then
    ScreenFail("order 256 id out of range");
  fi;
  G := SmallGroup(256, i);
  kind := CheckLarge(G, 512);
  Note(G, kind);
od;
Print("order 256 sample ", Length(ids256), " ms ", Runtime() - t, "\n");

before511 := S.checked;;
RunOrders([511], 3, 4096);
S.tested511 := S.checked > before511;

for p in Filtered([48..ORDER_BOUND], IsPrimeInt) do
  G := CyclicGroup(p);
  kind := TowerClass(G, 3, 4096);
  Note(G, kind);
od;
Print("primes through ", ORDER_BOUND, " done\n");

for o in [2, 4, 8, 16, 32] do
  for Q in AllSmallGroups(o) do
    if Size(AutomorphismGroup(Q)) > 100000 then
      continue;
    fi;
    cen := OrbitCensus(Q);
    S.orbitN := S.orbitN + 1;
    for H in cen[3] do
      kind := CheckLarge(H, 512);
      if kind = "bad" then
        ScreenFail("extension rep is a period>1 counterexample");
      fi;
    od;
  od;
  Print("orbits order ", o, " census ", S.orbitN, "\n");
od;

for H in [
  CyclicGroup(512),
  DihedralGroup(512),
  QuaternionGroup(512),
  AbelianGroup([2, 256]),
  AbelianGroup([4, 128]),
  AbelianGroup([8, 64]),
  AbelianGroup([16, 32]),
  AbelianGroup([2, 2, 128]),
  AbelianGroup([2, 4, 64]),
  AbelianGroup([4, 4, 32])
] do
  if ExamineIncoming(H) then
    S.incomingN := S.incomingN + 1;
  fi;
od;

for i in Concatenation([1, 537], List([1..24], j -> 1 + j * 2200)) do
  if i > NrSmallGroups(256) then
    continue;
  fi;
  Q := SmallGroup(256, i);
  if Size(AutomorphismGroup(Q)) > 20000 then
    continue;
  fi;
  M := TrivModule(Q, 1);
  cc := TwoCohomology(Q, M);
  if Dimension(Source(cc.cohom)) > 12 then
    continue;
  fi;
  cen := OrbitCensus(Q);
  S.orbitN := S.orbitN + 1;
  for H in cen[3] do
    if ExamineIncoming(H) then
      S.incomingN := S.incomingN + 1;
    fi;
  od;
od;
Print("incoming ", S.incomingN, " orbits ", S.orbitN, "\n");

if S.checked < 1000 then ScreenFail("subrange too small"); fi;
if S.fixedN < 1 then ScreenFail("no fixed point; implication vacuous"); fi;
if S.nonfixedN < 1 then ScreenFail("no non-fixed group tested"); fi;
if S.sameOrder < 1 then ScreenFail("no equal-order non-fixed Aut image"); fi;
if S.orbitN < 1 then ScreenFail("no central-extension orbit count"); fi;
if S.incomingN < 1 then ScreenFail("no incoming edge from order >=512"); fi;
if not S.d8fixed then ScreenFail("D8 was not confirmed in the search"); fi;
if not S.tested511 then ScreenFail("order 511 was not tested"); fi;
if not EXPECT_AUT_ISO then
  ScreenFail("swapped conclusion fails: fixed points have Aut iso G");
fi;

Print("checked ", S.checked, " fixed ", S.fixedN, " nonfixed ", S.nonfixedN,
      " sameOrder ", S.sameOrder, " incoming ", S.incomingN, "\n");
ScreenPass();
