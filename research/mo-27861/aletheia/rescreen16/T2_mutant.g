Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# T2 MUTANT (false variant: "1+" dropped, bound uses m - t*min(h,d(B))): local inequality
#   log2|X:Z2(X)| >= h + max(0, m - t(1+min(h,d(B)))) + log2|P:Z3(P)|
# under hypothesis  t<min(d,s)  or  (t=s<d and B acts nontrivially on S),
# and always m <= t*2^h.  Since Z2(X) maps into Z2(B) for X ->> B, X=B is the
# strongest instance; we test X=B for several choices of B.

Reset(GlobalMersenneTwister, 20261222);;

T2Bound := function(m, t, h, dB, cP)
  return h + Maximum(0, m - t*Minimum(h, dB)) + cP;
end;

UpperZ := function(G, j)
  local Z, i, hom;
  Z := TrivialSubgroup(G);
  for i in [1..j] do
    hom := NaturalHomomorphismByNormalSubgroup(G, Z);
    Z := PreImage(hom, Centre(Image(hom)));
  od;
  return Z;
end;

Lg := n -> LogInt(n, 2);

nTested := 0;; nHyp := 0;; nTight := 0;; nBig := 0;;

# Returns record of data for B (given as perm subgroup of Image(iso)) or fails.
CheckB := function(P, A, iso, Ep, Sgens, d, s, cP, Bp, label)
  local m, t, h, dB, cB, gen, aut, nontriv, z, hyp, bd;
  m := d*s;
  if not IsSubgroup(Bp, Ep) then ScreenFail(Concatenation("E not in B ", label)); fi;
  if not IsPGroup(Bp) or PrimePGroup(Bp) <> 2 then ScreenFail(Concatenation("B not 2-group ", label)); fi;
  t := Lg(Size(Intersection(Ep, Centre(Bp))));
  h := Lg(Index(Bp, Centralizer(Bp, Ep)));
  dB := Lg(Index(Bp, FrattiniSubgroup(Bp)));
  cB := Lg(Index(Bp, UpperZ(Bp, 2)));
  # always m <= t*2^h
  if m > t * 2^h then ScreenFail(Concatenation("m > t*2^h ", label)); fi;
  nontriv := false;
  for gen in GeneratorsOfGroup(Bp) do
    aut := PreImagesRepresentative(iso, gen);
    for z in Sgens do
      if Image(aut, z) <> z then nontriv := true; fi;
    od;
  od;
  hyp := (t < Minimum(d, s)) or (t = s and s < d and nontriv);
  nTested := nTested + 1;
  if hyp then
    nHyp := nHyp + 1;
    bd := T2Bound(m, t, h, dB, cP);
    if bd = cB then nTight := nTight + 1; fi;
    if Maximum(0, m - t*Minimum(h, dB)) > 0 then nBig := nBig + 1; fi;
    if cB < bd then
      Print("violation ", label, " |B|=", Size(Bp), " m=", m, " t=", t, " h=", h,
            " dB=", dB, " cP=", cP, " cB=", cB, " bound=", bd, "\n");
      ScreenFail(Concatenation("local inequality violated ", label));
    fi;
  fi;
  return rec(size := Size(Bp), m := m, t := t, h := h, dB := dB, cB := cB, hyp := hyp,
             bound := T2Bound(m, t, h, dB, cP));
end;

AnalyseP := function(P, label, doExtra)
  local Phi, d, S, s, Sgens, gens, A, iso, Ap, Eauts, i, z, imgs, f, Ep, Ip, Syl,
        Bc, Bm, cP, res, k, g;
  Phi := FrattiniSubgroup(P);
  d := Lg(Index(P, Phi));
  S := Intersection(Centre(P), Phi);
  if Size(S) = 1 then return fail; fi;
  S := Omega(S, 2, 1);
  s := Lg(Size(S));
  if d = 0 or s = 0 then return fail; fi;
  if not IsElementaryAbelian(S) then ScreenFail("S not elem ab"); fi;
  Sgens := MinimalGeneratingSet(S);
  if Length(Sgens) <> s then ScreenFail("S gens"); fi;
  gens := MinimalGeneratingSet(P);
  if Length(gens) <> d then ScreenFail("P gens"); fi;
  A := AutomorphismGroup(P);
  if Size(A) <> Size(AutSucc(P)) then ScreenFail(Concatenation("|Aut| mismatch ", label)); fi;
  iso := IsomorphismPermGroup(A);
  Ap := Image(iso);
  Eauts := [];
  for i in [1..d] do
    for z in Sgens do
      imgs := ShallowCopy(gens);
      imgs[i] := gens[i]*z;
      f := GroupHomomorphismByImages(P, P, gens, imgs);
      if f = fail or not IsBijective(f) then ScreenFail("central shift not aut"); fi;
      Add(Eauts, f);
    od;
  od;
  Ep := Group(List(Eauts, e -> ImagesRepresentative(iso, e)), One(Ap));
  if Size(Ep) <> 2^(d*s) or not IsElementaryAbelian(Ep) then
    ScreenFail(Concatenation("E wrong size ", label));
  fi;
  Ip := Group(List(GeneratorsOfGroup(P), g -> ImagesRepresentative(iso, ConjugatorAutomorphism(P, g))), One(Ap));
  if Size(Ip) <> Index(P, Centre(P)) then ScreenFail("Inn size"); fi;
  cP := Lg(Index(P, UpperZ(P, 3)));
  Syl := SylowSubgroup(Ap, 2);
  if not IsSubgroup(Syl, Ip) then ScreenFail("Inn not in Sylow"); fi;
  res := [];
  Add(res, CheckB(P, A, iso, Ep, Sgens, d, s, cP, Syl, Concatenation(label, " Syl")));
  if doExtra then
    Bc := ClosureGroup(Ep, Ip);
    Add(res, CheckB(P, A, iso, Ep, Sgens, d, s, cP, Bc, Concatenation(label, " <E,Inn>")));
    for k in [1..2] do
      Bm := ClosureGroup(Bc, Random(Syl));
      Add(res, CheckB(P, A, iso, Ep, Sgens, d, s, cP, Bm, Concatenation(label, " mid")));
    od;
    # a non-Sylow conjugate-type intermediate: Bc together with Z(Syl)
    Bm := ClosureGroup(Bc, Centre(Syl));
    Add(res, CheckB(P, A, iso, Ep, Sgens, d, s, cP, Bm, Concatenation(label, " <E,Inn,Z(Syl)>")));
  fi;
  return res;
end;

# ---- sharp example: SmallGroup(64,85) ----
P := SmallGroup(64, 85);;
r := AnalyseP(P, "64_85", false)[1];;
Print("64_85 data: ", r, "\n");
if [r.size, r.m, r.t, r.h, r.cB] <> [1024, 6, 1, 3, 5] then ScreenFail("64_85 data mismatch"); fi;
if not r.hyp then ScreenFail("64_85 hypothesis fails"); fi;
if r.bound <> r.cB then ScreenFail("64_85 not sharp"); fi;
# independent check of |B| and log|B:Z2(B)| via the trusted AutSucc
Q := SylowSubgroup(AutSucc(P), 2);;
if Size(Q) <> 1024 or Lg(Index(Q, UpperZ(Q, 2))) <> 5 then ScreenFail("64_85 AutSucc cross-check"); fi;

# ---- all 2-groups of order 4..64, plus a sample of order 128 ----
for n in [2..6] do
  for k in [1..NumberSmallGroups(2^n)] do
    AnalyseP(SmallGroup(2^n, k), Concatenation(String(2^n), "_", String(k)), true);
  od;
  Print("order ", 2^n, " done: tested=", nTested, " hyp=", nHyp, " tight=", nTight, " nontrivMax=", nBig, "\n");
od;
for k in [1, 4 .. 2326] do
  AnalyseP(SmallGroup(128, k), Concatenation("128_", String(k)), true);
od;
Print("order 128 sample done: tested=", nTested, " hyp=", nHyp, " tight=", nTight, " nontrivMax=", nBig, "\n");

if nHyp < 50 then ScreenFail("too few hypothesis cases"); fi;
if nBig < 5 then ScreenFail("too few cases with positive max term"); fi;
ScreenPass();
