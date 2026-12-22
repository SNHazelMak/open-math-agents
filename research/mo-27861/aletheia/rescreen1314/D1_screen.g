Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Claim D1, computable consequences.
# F_A(N) = Hom(A, Z(N)) rtimes Aut(N), A given by elementary-divisor orders.
# RequireEqualOrders = false is the mutant (drops "and equal orders").
RequireEqualOrders := true;

CyclicExponent := function(gen, x)
  local e;
  for e in [0..Order(gen) - 1] do
    if gen^e = x then return e; fi;
  od;
  return fail;
end;

BuildA := function(inv)
  local A, projs, cgens, i, C, gen, newprojs;
  if inv = [] then
    return rec(A := TrivialGroup(IsPcGroup), projs := [], cgens := [], inv := inv);
  fi;
  C := CyclicGroup(IsPcGroup, inv[1]);
  gen := First(Elements(C), x -> Order(x) = inv[1]);
  A := C;
  projs := [IdentityMapping(A)];
  cgens := [gen];
  for i in [2..Length(inv)] do
    C := CyclicGroup(IsPcGroup, inv[i]);
    gen := First(Elements(C), x -> Order(x) = inv[i]);
    A := DirectProduct(A, C);
    newprojs := List(projs, p -> CompositionMapping(p, Projection(A, 1)));
    Add(newprojs, Projection(A, 2));
    projs := newprojs;
    Add(cgens, gen);
  od;
  return rec(A := A, projs := projs, cgens := cgens, inv := inv);
end;

HomOrder := function(inv, N)
  local c, d, Z;
  if inv = [] then return 1; fi;
  Z := Center(N);
  c := 1;
  for d in inv do
    c := c * Number(Elements(Z), z -> z^d = One(Z));
  od;
  return c;
end;

AbstractCopy := function(G)
  local iso;
  if Size(G) = 1 then return TrivialGroup(IsPcGroup); fi;
  if IsSolvableGroup(G) then
    iso := IsomorphismPcGroup(G);
  else
    iso := IsomorphismPermGroup(G);
  fi;
  return Image(iso);
end;

BuildFA := function(inv, N)
  local data, A, AN, p1, p2, e1, e2, gens, g, imgs, Z, i, d, omega, og, y, F;
  data := BuildA(inv);
  A := data.A;
  AN := DirectProduct(A, N);
  p1 := Projection(AN, 1);
  p2 := Projection(AN, 2);
  e1 := Embedding(AN, 1);
  e2 := Embedding(AN, 2);
  gens := [];
  for g in GeneratorsOfGroup(AutomorphismGroup(N)) do
    imgs := List(GeneratorsOfGroup(AN), x ->
      Image(e1, Image(p1, x)) * Image(e2, Image(g, Image(p2, x))));
    Add(gens, GroupHomomorphismByImages(AN, AN, GeneratorsOfGroup(AN), imgs));
  od;
  Z := Center(N);
  for i in [1..Length(inv)] do
    d := inv[i];
    omega := Filtered(Elements(Z), z -> z^d = One(Z));
    for og in GeneratorsOfGroup(Subgroup(Z, omega)) do
      y := List([1..Length(inv)], j -> One(Z));
      y[i] := og;
      imgs := List(GeneratorsOfGroup(AN), function(x)
        local a, e, j, shift;
        shift := One(Z);
        for j in [1..Length(inv)] do
          a := Image(data.projs[j], Image(p1, x));
          e := CyclicExponent(data.cgens[j], a);
          if e = fail then return fail; fi;
          shift := shift * y[j]^e;
        od;
        return x * Image(e2, shift);
      end);
      Add(gens, GroupHomomorphismByImages(AN, AN, GeneratorsOfGroup(AN), imgs));
    od;
  od;
  if ForAny(gens, g -> g = fail) then return fail; fi;
  if gens = [] then return TrivialGroup(IsPcGroup); fi;
  F := Group(gens);
  return AbstractCopy(F);
end;

SameGroup := function(G, H)
  if Size(G) <> Size(H) then return false; fi;
  if Size(G) = 1 then return true; fi;
  if IdGroupsAvailable(Size(G)) then
    return IdGroup(G) = IdGroup(H);
  fi;
  return IsomorphismGroups(G, H) <> fail;
end;

Hypercenter := function(G)
  local Z, prev, hom;
  Z := TrivialSubgroup(G);
  repeat
    prev := Z;
    hom := NaturalHomomorphismByNormalSubgroup(G, Z);
    Z := PreImage(hom, Center(Image(hom)));
  until Size(Z) = Size(prev);
  return Z;
end;

MustComplete := function(K)
  if Size(Center(K)) <> 1 or not SameGroup(AutSucc(K), K) then
    ScreenFail(Concatenation("not complete ", String(IdGroup(K))));
  fi;
end;

CheckFormula := function(K, N)
  local inv, autN, pred, AG, F, KF;
  inv := AbelianInvariants(K);
  autN := AutSucc(N);
  pred := Size(K) * HomOrder(inv, N) * Size(autN);
  if pred > 20000 then return; fi;
  AG := AutSucc(DirectProduct(K, N));
  if Size(AG) <> pred then
    ScreenFail(Concatenation("Aut order ", String(IdGroup(K)), " x ", String(IdGroup(N))));
  fi;
  if pred > 2000 or not IdGroupsAvailable(pred) then return; fi;
  F := BuildFA(inv, N);
  if F = fail or Size(F) <> pred / Size(K) then
    ScreenFail(Concatenation("F_A size ", String(IdGroup(K)), " x ", String(IdGroup(N))));
  fi;
  KF := DirectProduct(K, F);
  if not SameGroup(AG, KF) then
    ScreenFail(Concatenation("Aut iso ", String(IdGroup(K)), " x ", String(IdGroup(N))));
  fi;
end;

FollowWhileNilpotent := function(K, N, maxSteps)
  local inv, cur, i, F, AG, pred;
  inv := AbelianInvariants(K);
  cur := N;
  for i in [1..maxSteps] do
    if not IsNilpotentGroup(cur) then return i - 1; fi;
    if Size(K) * Size(cur) > 600 then return i - 1; fi;
    F := BuildFA(inv, cur);
    if F = fail then ScreenFail("tower build"); fi;
    pred := Size(K) * HomOrder(inv, cur) * Size(AutSucc(cur));
    AG := AutSucc(DirectProduct(K, cur));
    if Size(AG) <> pred or Size(F) <> pred / Size(K) then
      ScreenFail(Concatenation("tower order step ", String(i)));
    fi;
    if IdGroupsAvailable(Size(AG)) and not SameGroup(AG, DirectProduct(K, F)) then
      ScreenFail(Concatenation("tower iso step ", String(i), " ", String(IdGroup(K))));
    fi;
    cur := F;
  od;
  return maxSteps;
end;

ViaHolds := function(N, M)
  local h;
  h := Hypercenter(M);
  if not SameGroup(h, N) then return false; fi;
  if RequireEqualOrders and Size(M) <> Size(N) then return false; fi;
  return true;
end;

# --- complete bases, several abelianizations ---
Ks := [SmallGroup(6, 1), SmallGroup(20, 3), SmallGroup(24, 12), SmallGroup(42, 1)];
for K in Ks do MustComplete(K); od;
if AbelianInvariants(Ks[1]) <> [2] then ScreenFail("A(S3)"); fi;
if AbelianInvariants(Ks[2]) <> [4] then ScreenFail("A(Hol5)"); fi;
if AbelianInvariants(Ks[3]) <> [2] then ScreenFail("A(S4)"); fi;
if AbelianInvariants(Ks[4]) <> [2, 3] then ScreenFail("A(Hol7)"); fi;

# Construction fingerprints, independent of K.
if not SameGroup(BuildFA([2], SmallGroup(4, 2)), SmallGroup(24, 12)) then
  ScreenFail("F_C2(V4) not S4");
fi;
if not SameGroup(BuildFA([2], SmallGroup(4, 1)), SmallGroup(4, 2)) then
  ScreenFail("F_C2(C4) not V4");
fi;
if not SameGroup(BuildFA([2, 2], SmallGroup(2, 1)), SmallGroup(4, 2)) then
  ScreenFail("F_C2^2(C2)");
fi;
if IsNilpotentGroup(BuildFA([2], SmallGroup(4, 2))) then
  ScreenFail("F_C2(V4) nilpotent");
fi;

Print("formula sweep\n");
for K in Ks do
  for n in [1, 2, 3, 4, 5, 7, 8, 9, 16, 25, 27] do
    if Size(K) >= 24 and n > 9 then continue; fi;
    if Size(K) = 42 and n > 8 then continue; fi;
    if not IdGroupsAvailable(n) then continue; fi;
    for N in AllSmallGroups(Size, n, IsNilpotentGroup, true) do
      CheckFormula(K, N);
    od;
  od;
od;

Print("tower\n");
# Two nilpotent steps: C4 |-> V4 |-> S4, and the formula applies on the first two.
if FollowWhileNilpotent(SmallGroup(6, 1), SmallGroup(4, 1), 2) < 2 then
  ScreenFail("S3 x C4 did not stay nilpotent for two steps");
fi;
if FollowWhileNilpotent(SmallGroup(24, 12), SmallGroup(4, 1), 2) < 2 then
  ScreenFail("S4 x C4 did not stay nilpotent for two steps");
fi;
if FollowWhileNilpotent(SmallGroup(6, 1), SmallGroup(8, 3), 2) < 1 then
  ScreenFail("S3 x D8");
fi;
# Hol(C5) has A = C4, not C2: one nilpotent step on C3 (Hom trivial) and on C2.
if FollowWhileNilpotent(SmallGroup(20, 3), SmallGroup(2, 1), 2) < 1 then
  ScreenFail("Hol5 x C2");
fi;

# S4 x C2^2: step 1 holds, step 2 does not, because F_A(C2^2) is not nilpotent.
S4 := SmallGroup(24, 12);
V4 := SmallGroup(4, 2);
F1 := BuildFA([2], V4);
if IsNilpotentGroup(F1) then ScreenFail("restriction example still nilpotent"); fi;
if not SameGroup(AutSucc(DirectProduct(S4, V4)), DirectProduct(S4, F1)) then
  ScreenFail("S4 x C2^2 step 1");
fi;
tower2 := AutSucc(AutSucc(DirectProduct(S4, V4)));
F2 := BuildFA(AbelianInvariants(S4), F1);
if Size(tower2) = Size(S4) * Size(F2) then
  ScreenFail("nilpotency restriction was not necessary");
fi;

Print("cancellation\n");
# K x N ~= K x N' iff N ~= Z_infty(N') and |N| = |N'|.
for K in [SmallGroup(6, 1), SmallGroup(20, 3), SmallGroup(24, 12)] do
  for n in [1, 2, 3, 4, 8] do
    for N in AllSmallGroups(Size, n, IsNilpotentGroup, true) do
      for m in [1..12] do
        for M in AllSmallGroups(m) do
          if Size(M) = Size(N) then
            iso := SameGroup(DirectProduct(K, N), DirectProduct(K, M));
          else
            iso := false;
          fi;
          if iso <> ViaHolds(N, M) then
            ScreenFail(Concatenation("cancellation ", String(IdGroup(K)), " ",
              String(IdGroup(N)), " ", String(IdGroup(M))));
          fi;
          if not SameGroup(Hypercenter(DirectProduct(K, M)), Hypercenter(M)) then
            ScreenFail(Concatenation("hypercenter split ", String(IdGroup(K))));
          fi;
        od;
      od;
    od;
  od;
od;

Print("twisted orbits\n");
# Representative subrange of "every twisted 2-orbit member has order >= 256":
# no nonconstant F_A-period-2 pair with both orders <= 32, among groups of
# order <= 16 (any) and 2-groups of order 32, for the listed twisting types.
# Types include repeated elementary-divisor orders, which the claim forbids.
twistTypes := [[2], [3], [4], [5], [8], [2, 2], [2, 3], [2, 4], [3, 3], [2, 2, 2]];
for n in [1..16] do
  for N in AllSmallGroups(n) do
    for inv in twistTypes do
      pred := HomOrder(inv, N) * Size(AutomorphismGroup(N));
      if pred > 32 or pred = 0 then continue; fi;
      F := BuildFA(inv, N);
      if F = fail or Size(F) <> pred then ScreenFail("scan build"); fi;
      if SameGroup(F, N) then continue; fi;
      if HomOrder(inv, F) * Size(AutomorphismGroup(F)) <> Size(N) then continue; fi;
      F2 := BuildFA(inv, F);
      if F2 <> fail and SameGroup(F2, N) then
        if Size(N) < 256 or Size(F) < 256 then
          ScreenFail(Concatenation("twisted 2-orbit below 256 ", String(inv)));
        fi;
        if Length(Set(inv)) <> Length(inv) then
          ScreenFail("elementary divisors not pairwise distinct");
        fi;
        if Maximum(Size(N), Size(F)) < 512 then
          ScreenFail("maximum member below 512");
        fi;
      fi;
    od;
  od;
od;
for N in AllSmallGroups(32) do
  for inv in [[2], [4], [2, 2], [2, 4]] do
    pred := HomOrder(inv, N) * Size(AutomorphismGroup(N));
    if pred > 32 then continue; fi;
    F := BuildFA(inv, N);
    if F = fail or Size(F) <> pred then ScreenFail("scan32 build"); fi;
    if SameGroup(F, N) then continue; fi;
    if HomOrder(inv, F) * Size(AutomorphismGroup(F)) <> Size(N) then continue; fi;
    if SameGroup(BuildFA(inv, F), N) then
      ScreenFail("twisted 2-orbit at order 32");
    fi;
  od;
od;

# No all-direct period-2 witness with nilpotent part of order <= 8 and
# partner <= 32 arises from these complete bases (both sides of the iff are
# empty in this subrange: no twisted 2-orbit above, and the F_A orbit does
# not return).
for K in Ks do
  inv := AbelianInvariants(K);
  for n in [1, 2, 3, 4, 8] do
    for N in AllSmallGroups(Size, n, IsNilpotentGroup, true) do
      F := BuildFA(inv, N);
      if F = fail or not IsNilpotentGroup(F) then continue; fi;
      if Size(F) > 32 then continue; fi;
      if SameGroup(F, N) then continue; fi;
      F2 := BuildFA(inv, F);
      if IsNilpotentGroup(F) and F2 <> fail and SameGroup(F2, N) then
        ScreenFail("all-direct period 2 in subrange");
      fi;
    od;
  od;
od;

ScreenPass();
