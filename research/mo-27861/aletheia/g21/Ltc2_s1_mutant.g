Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# Independent screen for claim Ltc2.  Interpretation: "gain" of an edge P -> F_A(P) is |F_A(P)|/|P|;
# "binary" = is a 2-group.
# ---- claim parameters (the mutant file changes exactly one of these) ----
RATIO_BOUND := 4;      # MUTANT (true value 2): hypothesis |F_A(P)| <= RATIO_BOUND*|P|
GAIN_MIN := 4;         # two-step consequence: gain >= GAIN_MIN except D8 with cyclic twist
CYC_LIST := [[8,3],[16,8]];
C2_LIST := [[8,3],[16,8],[16,6],[32,11],[32,17],[64,31],[64,51],[128,133],[128,160],
            [256,502],[256,538],[512,2014],[512,2041]];
D8_TAIL := [8,16,256,65536,2^42];
# --------------------------------------------------------------------------
Is2Pow := n -> n = 1 or (IsPrimePowerInt(n) and n mod 2 = 0);
IsCycTw := inv -> Length(inv) = 1;
HomOrd := function(G, inv)
  local z;
  z := AbelianInvariants(Centre(G));
  return Product(List(inv, e -> Product(List(z, x -> Gcd(x, e)))));
end;
# Explicit construction of F_A(G) = Hom(A,Z(G)) x| Aut(G), Hom(A,Z) = (+)_i Omega_{e_i}(Z).
Succ := function(G, inv)
  local AG, Z, Ns, NN, autN, gensA, gensNN, imgs, a, hom, S, i;
  if not IsPcGroup(G) then G := Image(IsomorphismPcGroup(G)); fi;
  AG := AutomorphismGroup(G);
  Z := Centre(G);
  Ns := List(inv, e -> Subgroup(Z, Filtered(Elements(Z), z -> IsOne(z^e))));
  NN := DirectProduct(Ns);
  autN := AutomorphismGroup(NN);
  gensA := GeneratorsOfGroup(AG);
  gensNN := Concatenation(List([1..Length(Ns)], i ->
              List(GeneratorsOfGroup(Ns[i]), x -> Image(Embedding(NN, i), x))));
  imgs := List(gensA, a -> GroupHomomorphismByImages(NN, NN, gensNN,
            Concatenation(List([1..Length(Ns)], i ->
              List(GeneratorsOfGroup(Ns[i]), x -> Image(Embedding(NN, i), Image(a, x)))))));
  hom := GroupHomomorphismByImages(AG, autN, gensA, imgs);
  S := SemidirectProduct(AG, hom, NN);
  S := Image(IsomorphismPcGroup(S));
  if Size(S) <> Size(AG) * HomOrd(G, inv) then ScreenFail("construction size mismatch"); fi;
  return S;
end;
Predicted := function(id, inv)   # claim: (P,A) has |F| <= RATIO_BOUND |P| iff listed
  return (id in CYC_LIST and IsCycTw(inv)) or (inv = [2] and id in C2_LIST);
end;
TWISTS := [[2],[4],[8],[16],[32],[2,2],[2,4],[4,4],[2,2,2]];
AUTS := [];
for n in [2,4,8,16,32,64,128] do
  AUTS[n] := List([1..NumberSmallGroups(n)], id -> Size(AutomorphismGroup(SmallGroup(n, id))));
od;
Print("aut table ok\n");

# ---- sanity: construction & trusted AutSucc agree ----
if IdGroup(Succ(SmallGroup(8,3), [2])) <> [16,11] then ScreenFail("F_C2(D8) should be C2xD8"); fi;
for id in [[16,7],[16,6],[32,11]] do
  if Size(AutSucc(SmallGroup(id[1],id[2]))) <> Size(AutomorphismGroup(SmallGroup(id[1],id[2]))) then
    ScreenFail("AutSucc size mismatch"); fi;
od;

# ---- Part 1: exhaustive over all nonabelian P of order <= 128 ----
for n in [8,16,32,64,128] do
  for id in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, id);
    if IsAbelian(P) then continue; fi;
    aP := AUTS[n][id];
    if not Is2Pow(aP) then
      if [n,id] in C2_LIST then ScreenFail(Concatenation("listed group has non-2-group Aut ", String([n,id]))); fi;
      continue;
    fi;
    for inv in TWISTS do
      f := HomOrd(P, inv) * aP;
      if f > 1024 then
        if Predicted([n,id], inv) then ScreenFail(Concatenation("listed case exceeds 1024 ", String([n,id,inv]))); fi;
        continue;
      fi;
      if f <= RATIO_BOUND * n then
        if f <> 2 * n then ScreenFail(Concatenation("no equality at ", String([n,id,inv,f]))); fi;
        if not Predicted([n,id], inv) then ScreenFail(Concatenation("unlisted case ", String([n,id,inv,f]))); fi;
      elif Predicted([n,id], inv) then
        ScreenFail(Concatenation("listed case fails ratio ", String([n,id,inv,f])));
      fi;
    od;
  od;
od;
Print("part1 ok\n");

# ---- Part 2: listed groups of order 256, 512 ----
for id in Filtered(C2_LIST, x -> x[1] >= 256) do
  P := SmallGroup(id[1], id[2]);
  if IsAbelian(P) then ScreenFail("listed group abelian"); fi;
  aP := Size(AutomorphismGroup(P));
  if not Is2Pow(aP) then ScreenFail(Concatenation("Aut not 2-group ", String(id))); fi;
  for inv in TWISTS do
    f := HomOrd(P, inv) * aP;
    if f <= 1024 and f <= RATIO_BOUND * id[1] then
      if f <> 2 * id[1] or not Predicted(id, inv) then ScreenFail(Concatenation("big case ", String([id, inv, f]))); fi;
    elif Predicted(id, inv) then ScreenFail(Concatenation("big listed fails ", String([id, inv, f])));
    fi;
  od;
od;
Print("part2 ok\n");

# ---- Part 3: only D8 has a 2-group second successor; two-step gain bound ----
cases := Concatenation(List(C2_LIST, x -> [x, [2]]), [[[8,3],[4]], [[8,3],[8]], [[16,8],[4]], [[16,8],[8]]]);
for c in cases do
  F := Succ(SmallGroup(c[1][1], c[1][2]), c[2]);
  b := Is2Pow(Size(AutomorphismGroup(F)));
  if b <> (c[1] = [8,3]) then ScreenFail(Concatenation("binary second successor mismatch ", String(c))); fi;
od;
# all two-step-2-group nonabelian cases of order <= 64 with |F|<=1024: gain >= GAIN_MIN unless D8 cyclic
minseen := infinity;
for n in [8,16,32,64] do
  for id in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, id);
    if IsAbelian(P) then continue; fi;
    aP := AUTS[n][id];
    if not Is2Pow(aP) then continue; fi;
    for inv in [[2],[4],[2,2]] do
      f := HomOrd(P, inv) * aP;
      if f > 1024 or f / n > GAIN_MIN then continue; fi;   # gain > GAIN_MIN is never a violation
      F := Succ(P, inv);
      if not Is2Pow(Size(AutomorphismGroup(F))) then continue; fi;
      if [n,id] = [8,3] and IsCycTw(inv) then continue; fi;
      if f / n < GAIN_MIN then ScreenFail(Concatenation("two-step gain below bound ", String([n,id,inv,f/n]))); fi;
      minseen := Minimum(minseen, f / n);
    od;
  od;
od;
F := Succ(SmallGroup(16,7), [2]);
if Size(F) / 16 <> GAIN_MIN or not Is2Pow(Size(AutomorphismGroup(F))) then ScreenFail("D16 under C2 does not attain bound"); fi;
if minseen <> GAIN_MIN then ScreenFail("bound not sharp"); fi;
# D8 itself under cyclic twist must indeed be exceptional (gain < GAIN_MIN with both successors 2-groups)
F := Succ(SmallGroup(8,3), [2]);
if not (Size(F) / 8 < GAIN_MIN and Is2Pow(Size(AutomorphismGroup(F)))) then ScreenFail("D8 not exceptional"); fi;
Print("part3 ok\n");

# ---- Part 4: gain <= 2 sources and non-increasing edges, all groups of order <= 128 ----
for inv in [[2],[4],[2,2]] do
  src := [[1,1]]; ni := [[1,1]];   # trivial group: F = 1
  for n in [2,4,8,16,32,64,128] do
    for id in [1..NumberSmallGroups(n)] do
      P := SmallGroup(n, id);
      f := HomOrd(P, inv) * AUTS[n][id];
      if f <= 2 * n then Add(src, [n,id]); fi;
      if f <= n then
        Add(ni, [n,id]);
        if not IsCyclic(P) then ScreenFail(Concatenation("non-increasing edge from noncyclic ", String([n,id,inv]))); fi;
        if f <> n then ScreenFail("non-increasing edge is not a tie"); fi;
      fi;
    od;
  od;
  # claim predicts: cyclic sources (8 up to order 128 incl. trivial) + listed nonabelian ones of order <= 128
  exp := 8 + Number(Filtered(C2_LIST, x -> x[1] <= 128), x -> Predicted(x, inv));
  expni := [[2],[4],[2,2]];
  if Length(src) <> exp then ScreenFail(Concatenation("gain<=2 source count ", String([inv, Length(src), exp]))); fi;
  if Length(ni) <> [8,2,1][Position(expni, inv)] then ScreenFail(Concatenation("non-increasing count ", String([inv, Length(ni)]))); fi;
od;
Print("part4 ok\n");

# ---- Part 5: D8 tail under C2 ----
G := SmallGroup(8,3); tail := [8];
for k in [1..4] do G := Succ(G, [2]); Add(tail, Size(G)); Print("tail ", tail, "\n"); od;
if tail <> D8_TAIL then ScreenFail(Concatenation("D8 tail ", String(tail))); fi;
ScreenPass();
