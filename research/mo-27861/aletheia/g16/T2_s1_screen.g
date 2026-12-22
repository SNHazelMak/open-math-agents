Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Independent screen of claim T2. BoundShift=0 is the stated local lower bound.
# A shift of +1 is the minimally false strengthening rejected by T2_s1_mutant.g.
BoundShift := 0;

Require := function(cond, reason)
  if not cond then
    ScreenFail(reason);
  fi;
end;

TwoLog := function(n)
  local k;
  if not IsPosInt(n) then return fail; fi;
  k := LogInt(n, 2);
  if 2 ^ k <> n then return fail; fi;
  return k;
end;

# UpperCentralSeries returns [Z_c, ..., Z_1, Z_0].
UpperTerm := function(G, k)
  local ser, c;
  ser := UpperCentralSeries(G);
  c := Length(ser) - 1;
  if k >= c then return G; fi;
  return ser[Length(ser) - k];
end;

IterUpper := function(G, k)
  local Z, i, nat;
  Z := TrivialSubgroup(G);
  for i in [1 .. k] do
    if Size(Z) = Size(G) then return G; fi;
    nat := NaturalHomomorphismByNormalSubgroup(G, Z);
    Z := PreImage(nat, Center(Image(nat)));
  od;
  return Z;
end;

D8check := SmallGroup(8, 3);
Require(UpperTerm(D8check, 1) = Center(D8check), "UCS index");
D32check := DihedralGroup(32);
Require(Size(UpperTerm(D32check, 3)) = Size(IterUpper(D32check, 3)), "UCS vs iterative");
Require(TwoLog(Index(D32check, UpperTerm(D32check, 3))) = 2, "D32 Z3");

ActsNontrivially := function(B, S)
  local b, s;
  for b in GeneratorsOfGroup(B) do
    for s in GeneratorsOfGroup(S) do
      if Image(b, s) <> s then return true; fi;
    od;
  od;
  return false;
end;

ExtendToSylow := function(AutG, seed)
  local B, N, S, step;
  B := seed;
  for step in [1 .. 40] do
    N := Normalizer(AutG, B);
    S := SylowSubgroup(N, 2);
    if Size(S) <= Size(B) then return B; fi;
    B := S;
  od;
  return fail;
end;

# E = central shifts by Hom(V,S), inside AutomorphismGroup(P).
LocalData := function(P)
  local Fratt, nat, pcv, H, sels, S, pcs, d, s, AutG, inn, gens, i, j, x, coeffs, imgs, phi, egens, shift, Bmin, syl, out, e;
  Fratt := FrattiniSubgroup(P);
  if Size(Fratt) = 1 then return fail; fi;
  nat := NaturalHomomorphismByNormalSubgroup(P, Fratt);
  pcv := Pcgs(Image(nat));
  d := Length(pcv);
  if d = 0 then return fail; fi;
  H := Intersection(Center(P), Fratt);
  sels := Filtered(AsList(H), x -> x ^ 2 = One(H));
  if Length(sels) <= 1 then return fail; fi;
  S := Subgroup(H, sels);
  if not IsElementaryAbelian(S) or Size(S) = 1 then return fail; fi;
  pcs := Pcgs(S);
  s := Length(pcs);
  AutG := AutomorphismGroup(P);
  if Size(AutSucc(P)) <> Size(AutG) then
    ScreenFail("AutSucc size disagrees with AutomorphismGroup");
  fi;
  inn := InnerAutomorphismsAutomorphismGroup(AutG);
  gens := Pcgs(P);
  egens := [];
  for i in [1 .. d] do
    for j in [1 .. s] do
      imgs := [];
      for x in gens do
        coeffs := ExponentsOfPcElement(pcv, Image(nat, x));
        if coeffs[i] <> 0 then
          Add(imgs, x * pcs[j]);
        else
          Add(imgs, x);
        fi;
      od;
      phi := GroupHomomorphismByImages(P, P, gens, imgs);
      if not IsBijective(phi) or not (phi in AutG) then return fail; fi;
      Add(egens, phi);
    od;
  od;
  shift := Subgroup(AutG, egens);
  if Size(shift) <> 2 ^ (d * s) or not IsElementaryAbelian(shift) then return fail; fi;
  for e in GeneratorsOfGroup(shift) do
    for x in gens do
      if not (Image(e, x) * x ^ -1 in S) then return fail; fi;
    od;
    for x in GeneratorsOfGroup(S) do
      if Image(e, x) <> x then return fail; fi;
    od;
  od;
  Bmin := ClosureGroup(shift, inn);
  if not IsSubgroup(Bmin, shift) or not IsSubgroup(Bmin, inn) then return fail; fi;
  syl := ExtendToSylow(AutG, Bmin);
  if syl = fail or not IsPGroup(syl) or not IsSubgroup(syl, Bmin) then return fail; fi;
  if Size(syl) <> Size(SylowSubgroup(AutG, 2)) then return fail; fi;
  out := rec(d := d, s := s, m := d * s, AutG := AutG, shift := shift, inn := inn,
             Bmin := Bmin, syl := syl, S := S, P := P);
  return out;
end;

# Quantities in the local inequality. rhs is the claimed lower bound, unshifted.
Quant := function(data, B)
  local fixed, t, cBE, h, dB, extra, z3, lhs, moved, hyp1, hyp2;
  if not IsSubgroup(B, data.shift) or not IsSubgroup(B, data.inn) then
    return fail;
  fi;
  fixed := Intersection(data.shift, Centralizer(data.AutG, B));
  t := TwoLog(Size(fixed));
  cBE := Centralizer(B, data.shift);
  h := TwoLog(Index(B, cBE));
  dB := TwoLog(Index(B, FrattiniSubgroup(B)));
  if t = fail or h = fail or dB = fail then return fail; fi;
  extra := data.m - t * (1 + Minimum(h, dB));
  if extra < 0 then extra := 0; fi;
  z3 := TwoLog(Index(data.P, UpperTerm(data.P, 3)));
  lhs := TwoLog(Index(B, UpperTerm(B, 2)));
  if z3 = fail or lhs = fail then return fail; fi;
  if Size(UpperTerm(data.P, 3)) <> Size(IterUpper(data.P, 3)) then return fail; fi;
  if Size(UpperTerm(B, 2)) <> Size(IterUpper(B, 2)) then return fail; fi;
  moved := ActsNontrivially(B, data.S);
  hyp1 := t < Minimum(data.d, data.s);
  hyp2 := t = data.s and data.s < data.d and moved;
  return rec(t := t, h := h, dB := dB, m := data.m, lhs := lhs, rhs := h + extra + z3,
             z3 := z3, moved := moved, hyp1 := hyp1, hyp2 := hyp2, hyp := hyp1 or hyp2,
             sizeB := Size(B), always := data.m <= t * 2 ^ h, tightAlways := data.m = t * 2 ^ h);
end;

CheckPair := function(data, B, tag)
  local q, X, lhsX;
  q := Quant(data, B);
  if q = fail then
    ScreenFail(Concatenation(tag, " quantities failed"));
  fi;
  if not q.always then
    ScreenFail(Concatenation(tag, " m > t*2^h"));
  fi;
  if q.hyp and q.lhs < q.rhs + BoundShift then
    ScreenFail(Concatenation(tag, " local bound"));
  fi;
  # Direct product still surjects onto B; the ratio cannot drop.
  if q.hyp and Size(B) <= 1024 then
    X := DirectProduct(B, CyclicGroup(2));
    lhsX := TwoLog(Index(X, UpperTerm(X, 2)));
    if lhsX = fail or lhsX < q.lhs or lhsX < q.rhs + BoundShift then
      ScreenFail(Concatenation(tag, " surjection X=BxC2"));
    fi;
  fi;
  return q;
end;

# --- sharpness example named in the claim ---
Psharp := SmallGroup(64, 85);
dataSharp := LocalData(Psharp);
Require(dataSharp <> fail, "sharpness data");
Require(dataSharp.d = 3 and dataSharp.s = 2 and dataSharp.m = 6, "sharpness d,s");
Require(Size(dataSharp.AutG) = 1024, "sharpness |Aut|");
Require(Size(dataSharp.syl) = 1024, "sharpness Sylow");
qsharp := CheckPair(dataSharp, dataSharp.syl, "sharpness");
Require(qsharp.hyp1 and not qsharp.hyp2, "sharpness hypothesis branch");
Require(qsharp.sizeB = 1024 and qsharp.m = 6 and qsharp.t = 1 and qsharp.h = 3, "sharpness tuple m,t,h");
Require(qsharp.lhs = 5 and qsharp.z3 = 0 and qsharp.rhs = 5, "sharpness lhs=rhs=5");
Require(qsharp.tightAlways = false and 6 <= 1 * 2 ^ 3, "sharpness always slack");
# The stated bound is an equality here, so any +1 strengthening is false.
if BoundShift = 0 then
  Require(qsharp.lhs = qsharp.rhs, "sharpness equality");
fi;

stats := rec(
  sawHyp1 := qsharp.hyp1,
  sawHyp2 := false,
  sawEq := qsharp.lhs = qsharp.rhs and qsharp.hyp,
  sawStrict := false,
  sawZ3 := false,
  sawAlwaysEq := false,
  nPairs := 1
);

NoteQ := function(q)
  stats.nPairs := stats.nPairs + 1;
  if q.hyp1 then stats.sawHyp1 := true; fi;
  if q.hyp2 then stats.sawHyp2 := true; fi;
  if q.hyp and q.lhs = q.rhs then stats.sawEq := true; fi;
  if q.hyp and q.lhs > q.rhs then stats.sawStrict := true; fi;
  if q.hyp and q.z3 > 0 then stats.sawZ3 := true; fi;
  if q.tightAlways then stats.sawAlwaysEq := true; fi;
end;

CheckAndCount := function(P, tag)
  local data, q;
  data := LocalData(P);
  if data = fail then return; fi;
  q := CheckPair(data, data.syl, tag);
  NoteQ(q);
  q := CheckPair(data, data.Bmin, Concatenation(tag, "/min"));
  NoteQ(q);
  if q.hyp then
    # <E, Inn> centralizes E, so the hypothesis should not fire here.
    ScreenFail(Concatenation(tag, " unexpected hypothesis on <E,Inn>"));
  fi;
end;

ord := 0;
grp := 0;
for ord in [4, 8, 16, 32] do
  for grp in AllSmallGroups(Size, ord) do
    CheckAndCount(grp, Concatenation("ord", String(ord)));
  od;
od;

extra := [[64, 22], [64, 23], [64, 26], [64, 27], [64, 55], [64, 100], [64, 192],
          [128, 872], [128, 889], [128, 978]];
pair := 0;
for pair in extra do
  CheckAndCount(SmallGroup(pair[1], pair[2]), Concatenation("id", String(pair[1]), ".", String(pair[2])));
od;

# Every 2-subgroup between <E,Inn> and the Sylow, on the sharpness group.
inter := IntermediateSubgroups(dataSharp.syl, dataSharp.Bmin);
Require(Length(inter.subgroups) > 0, "no intermediate B");
for Bmid in inter.subgroups do
  NoteQ(CheckPair(dataSharp, Bmid, "sharp-intermediate"));
od;

Require(stats.sawHyp1, "hypothesis t<min(d,s) never bit");
Require(stats.sawHyp2, "hypothesis t=s<d with nontrivial S-action never bit");
Require(stats.sawEq, "no equality case");
Require(stats.sawStrict, "no strict inequality");
Require(stats.sawZ3, "Z3 term never positive under the hypothesis");
Require(stats.sawAlwaysEq, "always-clause m<=t*2^h never sharp");
Require(stats.nPairs > 20, "too few pairs");

# Periodic-orbit consequence: a nonconstant cycle of 2-groups of order < 2^22 is forbidden.
# Postcomposition action of Aut(P) on Hom(A,Z(P)).
threshold := 2 ^ 22;
Require(threshold = 4194304, "2^22");

HomOrder := function(Ab, Z)
  local inv, n, e;
  inv := AbelianInvariants(Ab);
  n := 1;
  for e in inv do
    n := n * Number(AsList(Z), z -> z ^ e = One(Z));
  od;
  return n;
end;

BuildFA := function(Ab, P)
  local Z, inv, comps, e, elts, N, AutG, gensA, gensN, imgs, a, actimgs, i, j, alpha, phi;
  Z := Center(P);
  inv := AbelianInvariants(Ab);
  if inv = [] then return fail; fi;
  comps := [];
  for e in inv do
    elts := Filtered(AsList(Z), z -> z ^ e = One(Z));
    Add(comps, Subgroup(Z, elts));
  od;
  if Length(comps) = 1 then
    N := comps[1];
  else
    N := DirectProduct(comps);
  fi;
  AutG := AutomorphismGroup(P);
  if not IsPGroup(AutG) then return "not2"; fi;
  if Size(N) * Size(AutG) > 128 then return "big"; fi;
  gensA := SmallGeneratingSet(AutG);
  gensN := SmallGeneratingSet(N);
  if gensN = [] then gensN := [One(N)]; fi;
  if gensA = [] then
    if Size(N) <> HomOrder(Ab, Z) then return fail; fi;
    return N;
  fi;
  imgs := [];
  for a in gensA do
    if Length(comps) = 1 then
      actimgs := List(gensN, n -> Image(a, n));
    else
      actimgs := [];
      for i in [1 .. Length(gensN)] do
        actimgs[i] := Product(List([1 .. Length(comps)],
          j -> Image(Embedding(N, j), Image(a, Image(Projection(N, j), gensN[i])))));
      od;
    fi;
    alpha := GroupHomomorphismByImages(N, N, gensN, actimgs);
    if not IsBijective(alpha) then return fail; fi;
    Add(imgs, alpha);
  od;
  phi := GroupHomomorphismByImages(AutG, AutomorphismGroup(N), gensA, imgs);
  return SemidirectProduct(AutG, phi, N);
end;

# Constant orbit is allowed below the threshold: F_{C2}(C2) ≅ C2.
FA_C2 := BuildFA(CyclicGroup(2), CyclicGroup(2));
Require(IsGroup(FA_C2) and IsomorphismGroups(FA_C2, CyclicGroup(2)) <> fail, "constant C2 orbit");
Require(Size(FA_C2) < threshold, "constant orbit below 2^22");

sawConstant := false;
ncycles := 0;
Ab := 0;
for Ab in [CyclicGroup(2), CyclicGroup(4), AbelianGroup([2, 2])] do
  for ord in [2, 4, 8, 16] do
    for grp in AllSmallGroups(Size, ord) do
      seen := [];
      cur := grp;
      for step in [1 .. 4] do
        if not IdGroupsAvailable(Size(cur)) then break; fi;
        idcur := IdGroup(cur);
        if idcur in seen then
          if Length(seen) = 1 then
            sawConstant := true;
          else
            ncycles := ncycles + 1;
            if ForAll(seen, id -> id[1] < threshold) then
              ScreenFail("nonconstant periodic orbit below 2^22");
            fi;
          fi;
          break;
        fi;
        Add(seen, idcur);
        img := BuildFA(Ab, cur);
        if not IsGroup(img) then break; fi;
        if Size(img) <> HomOrder(Ab, Center(cur)) * Size(AutomorphismGroup(cur)) then
          ScreenFail("F_A order");
        fi;
        if not IsPGroup(img) or Size(img) > 128 then break; fi;
        cur := img;
      od;
    od;
  od;
od;
Require(sawConstant, "no constant orbit observed");
Require(ncycles = 0, "nonconstant small cycle");

ScreenPass();
