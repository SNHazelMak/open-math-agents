Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# S25b screen. Claim: for every normal elementary abelian M of rank a(P)
# with C_P(M) > M, and W = P/M acting on M by conjugation,
# dim Z^1(W, M) >= a(P).
# Z^1 = crossed homomorphisms: f(xy) = f(x) + x.f(y) over F_p.
# BOUND_EXTRA = 0 is the claim. The mutant file uses 1.

BOUND_EXTRA := 0;

ApplyMat := function(vec, mat, p)
  local d, res, i, j, vij;
  d := Length(vec);
  res := List([1..d], x -> 0);
  for i in [1..d] do
    vij := vec[i] mod p;
    if vij <> 0 then
      for j in [1..d] do
        res[j] := (res[j] + vij * mat[i][j]) mod p;
      od;
    fi;
  od;
  return res;
end;

MatMul := function(A, B, p)
  local d, C, i;
  d := Length(A);
  C := [];
  for i in [1..d] do
    C[i] := ApplyMat(A[i], B, p);
  od;
  return C;
end;

IdentMatP := function(d)
  local I, i, j;
  I := [];
  for i in [1..d] do
    I[i] := List([1..d], j -> 0);
    I[i][i] := 1;
  od;
  return I;
end;

GeoMat := function(A, e, p)
  local d, S, Pw, k, i, j;
  d := Length(A);
  if e = 0 then
    return List([1..d], i -> List([1..d], j -> 0));
  fi;
  S := IdentMatP(d);
  if e = 1 then return S; fi;
  Pw := List(A, row -> ShallowCopy(row));
  for k in [1..e-1] do
    for i in [1..d] do
      for j in [1..d] do
        S[i][j] := (S[i][j] + Pw[i][j]) mod p;
      od;
    od;
    if k < e-1 then Pw := MatMul(Pw, A, p); fi;
  od;
  return S;
end;

ActionMat := function(g, mb, p)
  local d, mat, i, exp;
  d := Length(mb);
  mat := [];
  for i in [1..d] do
    exp := ExponentsOfPcElement(mb, mb[i]^g);
    mat[i] := List(exp, x -> x mod p);
  od;
  return mat;
end;

# Dimension of the F_p-space of 1-cocycles W -> M.
# Values on a pcgs are the variables; the cocycle identity on every pair
# is imposed as a linear system. Contains every cocycle, and nothing else.
DimZ1 := function(P, M)
  local p, d, mb, nat, W, elts, nW, posOf, mats, pcs, n, nt, Fmaps,
        t, k, j, e, prefix, GM, Ck, wpos, exp, eqs, x, y, xy, coord,
        row, F, rank, Av, diff, idx, one;
  p := PrimePGroup(P);
  d := LogInt(Size(M), p);
  if Size(M) = 1 then return 0; fi;
  mb := Pcgs(M);
  nat := NaturalHomomorphismByNormalSubgroup(P, M);
  W := Image(nat);
  if Size(W) = 1 then return 0; fi;
  elts := AsList(Elements(W));
  nW := Length(elts);
  posOf := NewDictionary(elts[1], true);
  mats := [];
  for x in [1..nW] do
    AddDictionary(posOf, elts[x], x);
    mats[x] := ActionMat(PreImagesRepresentative(nat, elts[x]), mb, p);
  od;
  idx := function(w)
    return LookupDictionary(posOf, w);
  end;
  pcs := Pcgs(W);
  n := Length(pcs);
  nt := n * d;
  Fmaps := List([1..nt], t -> List([1..nW], z -> List([1..d], u -> 0)));
  one := IdentMatP(d);
  for wpos in [1..nW] do
    exp := ExponentsOfPcElement(pcs, elts[wpos]);
    prefix := one;
    for k in [1..n] do
      e := exp[k];
      if e <> 0 then
        GM := GeoMat(mats[idx(pcs[k])], e, p);
        Ck := MatMul(GM, prefix, p);
        for j in [1..d] do
          t := (k - 1) * d + j;
          Fmaps[t][wpos] := ShallowCopy(Ck[j]);
        od;
        prefix := MatMul(prefix, mats[idx(pcs[k] ^ e)], p);
      fi;
    od;
  od;
  eqs := [];
  for x in [1..nW] do
    for y in [1..nW] do
      xy := idx(elts[x] * elts[y]);
      for coord in [1..d] do
        row := List([1..nt], z -> 0);
        for t in [1..nt] do
          diff := (Fmaps[t][xy][coord] - Fmaps[t][x][coord]) mod p;
          Av := ApplyMat(Fmaps[t][y], mats[x], p);
          row[t] := (diff - Av[coord]) mod p;
        od;
        Add(eqs, row);
      od;
    od;
  od;
  F := GF(p);
  rank := RankMat(List(eqs, row -> List(row, z -> z * One(F))));
  return nt - rank;
end;

# Independent enumeration of all maps W -> M with f(1)=0. Only for tiny |W|.
BruteDimZ1 := function(P, M)
  local p, d, mb, nat, W, elts, nW, posOf, mats, count, vals, assign, ii;
  p := PrimePGroup(P);
  d := LogInt(Size(M), p);
  mb := Pcgs(M);
  nat := NaturalHomomorphismByNormalSubgroup(P, M);
  W := Image(nat);
  elts := AsList(Elements(W));
  nW := Length(elts);
  posOf := NewDictionary(elts[1], true);
  for ii in [1..nW] do
    AddDictionary(posOf, elts[ii], ii);
  od;
  mats := List(elts, w -> ActionMat(PreImagesRepresentative(nat, w), mb, p));
  count := 0;
  vals := List([1..nW], i -> List([1..d], z -> 0));
  assign := function(pos)
    local v, c, a, b, got, predv, i, carry;
    if pos = nW + 1 then
      for a in [1..nW] do
        for b in [1..nW] do
          got := vals[LookupDictionary(posOf, elts[a] * elts[b])];
          predv := ApplyMat(vals[b], mats[a], p);
          for i in [1..d] do
            if got[i] <> (vals[a][i] + predv[i]) mod p then return; fi;
          od;
        od;
      od;
      count := count + 1;
      return;
    fi;
    if IsOne(elts[pos]) then
      assign(pos + 1);
      return;
    fi;
    v := List([1..d], z -> 0);
    repeat
      vals[pos] := ShallowCopy(v);
      assign(pos + 1);
      carry := 1;
      for i in [1..d] do
        v[i] := v[i] + carry;
        if v[i] = p then
          v[i] := 0;
        else
          carry := 0;
          break;
        fi;
      od;
    until carry = 1;
  end;
  assign(1);
  if count = 0 then return -1; fi;
  if p ^ LogInt(count, p) <> count then return -2; fi;
  return LogInt(count, p);
end;

Omega1OfCenter := function(G, p)
  local Z, gens, O;
  Z := Center(G);
  O := Omega(Z, p);
  gens := Filtered(Elements(Z), x -> Order(x) = p);
  if IsEmpty(gens) then
    if Size(O) <> 1 then
      ScreenFail("Omega1(Z) mismatch empty");
    fi;
    return TrivialSubgroup(Z);
  fi;
  if O <> Subgroup(Z, gens) then
    ScreenFail("Omega1(Z) mismatch Omega");
  fi;
  return O;
end;

EARank := function(G, p, cache)
  local id, A, r, xx, C, rr;
  id := IdGroup(G);
  if not IsBound(cache[id[1]]) then cache[id[1]] := []; fi;
  if IsBound(cache[id[1]][id[2]]) then return cache[id[1]][id[2]]; fi;
  A := Omega1OfCenter(G, p);
  r := LogInt(Size(A), p);
  if Size(A) < Size(G) then
    for xx in List(ConjugacyClasses(G), Representative) do
      if Order(xx) = p and not xx in A then
        C := Centralizer(G, xx);
        rr := EARank(C, p, cache);
        if rr > r then r := rr; fi;
      fi;
    od;
  fi;
  cache[id[1]][id[2]] := r;
  return r;
end;

EARankBrute := function(G, p)
  local best, H, s;
  best := 1;
  for H in SubgroupsSolvableGroup(G) do
    if IsElementaryAbelian(H) then
      s := Size(H);
      if s > 1 then
        best := Maximum(best, LogInt(s, p));
      fi;
    fi;
  od;
  return best;
end;

# Normal elementary abelian subgroups of order pa. M lies in Omega_1(P).
MaximalNormalEA := function(P, pa)
  local p, O, N, out, needNormal;
  p := PrimePGroup(P);
  O := Omega(P, p);
  out := [];
  if pa > Size(O) then return out; fi;
  needNormal := Size(O) < Size(P);
  for N in NormalSubgroups(O) do
    if Size(N) = pa and IsElementaryAbelian(N) then
      if (not needNormal) or IsNormal(P, N) then
        Add(out, N);
      fi;
    fi;
  od;
  return out;
end;

ActionAgreesCentral := function(P, M)
  local p, mb, g, mat, d, i, j, trivial;
  p := PrimePGroup(P);
  mb := Pcgs(M);
  d := Length(mb);
  trivial := true;
  for g in GeneratorsOfGroup(P) do
    mat := ActionMat(g, mb, p);
    for i in [1..d] do
      for j in [1..d] do
        if (i = j and mat[i][j] <> 1) or (i <> j and mat[i][j] <> 0) then
          trivial := false;
        fi;
      od;
    od;
  od;
  return trivial = IsCentral(P, M);
end;

BlankBucket := function()
  return rec(groups := 0, pairs := 0, eq := 0, strict := 0,
             proper := 0, central := 0, minSlack := 999);
end;

PrintBucket := function(label, b)
  Print("S25b ", label,
        " groups=", b.groups,
        " pairs=", b.pairs,
        " eq=", b.eq,
        " strict=", b.strict,
        " proper=", b.proper,
        " central=", b.central,
        " minSlack=", b.minSlack, "\n");
end;

RunScreen := function()
  local orders, expect, k, ord, n, i, P, p, a, r, pa, cands, M, C,
        dim, d, W, dW, free, bd, bucket, seen, examined, excluded,
        bruteN, bruteProper, homN, latticeOK, cache, t0, direct, N, same, b, witness;
  orders := [16, 32, 64, 128, 81, 243, 729, 625];
  expect := [14, 51, 267, 2328, 15, 67, 504, 15];
  for k in [1..Length(orders)] do
    if NumberSmallGroups(orders[k]) <> expect[k] then
      ScreenFail(Concatenation("library count ", String(orders[k])));
    fi;
  od;
  cache := [];
  latticeOK := 0;
  for ord in [16, 32, 81] do
    for i in [1..NumberSmallGroups(ord)] do
      P := SmallGroup(ord, i);
      p := PrimePGroup(P);
      if EARank(P, p, cache) <> EARankBrute(P, p) then
        ScreenFail(Concatenation("EARank mismatch ", String(ord), ",", String(i)));
      fi;
      latticeOK := latticeOK + 1;
    od;
  od;
  # Omega-restricted normal search must match NormalSubgroups on small orders.
  for ord in [16, 32] do
    p := PrimePGroup(SmallGroup(ord, 1));
    for i in [1..NumberSmallGroups(ord)] do
      P := SmallGroup(ord, i);
      a := EARank(P, p, cache);
      pa := p ^ a;
      cands := MaximalNormalEA(P, pa);
      direct := Filtered(NormalSubgroups(P),
                         N -> Size(N) = pa and IsElementaryAbelian(N));
      same := Length(cands) = Length(direct);
      if same then
        for N in cands do
          if not ForAny(direct, b -> b = N) then same := false; fi;
        od;
      fi;
      if not same then
        ScreenFail(Concatenation("normal-EA mismatch ", String(ord), ",", String(i)));
      fi;
    od;
  od;
  examined := 0;
  excluded := 0;
  bruteN := 0;
  bruteProper := 0;
  homN := 0;
  b := [BlankBucket(), BlankBucket()];
  t0 := Runtime();
  Print("S25b boundExtra=", BOUND_EXTRA, " latticeOK=", latticeOK, "\n");
  for ord in orders do
    n := NumberSmallGroups(ord);
    p := PrimePGroup(SmallGroup(ord, 1));
    Print("S25b order ", ord, " n ", n, " ms ", Runtime() - t0, "\n");
    for i in [1..n] do
      P := SmallGroup(ord, i);
      examined := examined + 1;
      if IdGroup(P) <> [ord, i] then
        ScreenFail(Concatenation("IdGroup ", String(ord), ",", String(i)));
      fi;
      if IsElementaryAbelian(P) then continue; fi;
      a := EARank(P, p, cache);
      r := LogInt(Size(Omega1OfCenter(P, p)), p);
      if a < r or p ^ a > Size(P) then
        ScreenFail(Concatenation("a(P) range ", String(ord), ",", String(i)));
      fi;
      pa := p ^ a;
      cands := MaximalNormalEA(P, pa);
      seen := false;
      for M in cands do
        if not IsNormal(P, M) or not IsElementaryAbelian(M) or Size(M) <> pa then
          ScreenFail("candidate invariant");
        fi;
        C := Centralizer(P, M);
        if not IsSubgroup(C, M) then ScreenFail("M not in centralizer"); fi;
        if Size(C) = Size(M) then
          excluded := excluded + 1;
          continue;
        fi;
        if Size(C) < Size(M) then ScreenFail("centralizer smaller than M"); fi;
        if not ActionAgreesCentral(P, M) then
          ScreenFail(Concatenation("action/central ", String(ord), ",", String(i)));
        fi;
        dim := DimZ1(P, M);
        d := a;
        W := P / M;
        if IsCentral(P, M) then
          dW := LogInt(Index(W, FrattiniSubgroup(W)), p);
          homN := homN + 1;
          if dim <> dW * d then
            ScreenFail(Concatenation("Hom mismatch ", String(ord), ",", String(i),
                       " dim=", String(dim), " hom=", String(dW * d)));
          fi;
        fi;
        free := d * (Size(W) - 1);
        if (p = 2 and free <= 12) or (p = 3 and free <= 6) or (p = 5 and free <= 4) then
          bd := BruteDimZ1(P, M);
          if bd <> dim then
            ScreenFail(Concatenation("brute mismatch ", String(ord), ",", String(i),
                       " dim=", String(dim), " brute=", String(bd)));
          fi;
          bruteN := bruteN + 1;
          if not IsCentral(P, M) then
            bruteProper := bruteProper + 1;
          fi;
        fi;
        if dim < a + BOUND_EXTRA then
          witness := Concatenation(
            "dim=", String(dim), " < a+extra=", String(a + BOUND_EXTRA),
            " group=", String(ord), ",", String(i),
            " r=", String(r), " |W|=", String(Size(W)),
            " central=", String(IsCentral(P, M)));
          if BOUND_EXTRA = 0 then
            ScreenFail(Concatenation("claim fails ", witness));
          else
            ScreenFail(Concatenation("rejected false bound ", witness));
          fi;
        fi;
        bucket := b[1];
        if r >= 2 then bucket := b[2]; fi;
        if not seen then
          bucket.groups := bucket.groups + 1;
          seen := true;
        fi;
        bucket.pairs := bucket.pairs + 1;
        if dim = a then
          bucket.eq := bucket.eq + 1;
        else
          bucket.strict := bucket.strict + 1;
        fi;
        if IsCentral(P, M) then
          bucket.central := bucket.central + 1;
        else
          bucket.proper := bucket.proper + 1;
        fi;
        if dim - a < bucket.minSlack then
          bucket.minSlack := dim - a;
        fi;
      od;
      if ord >= 128 and i mod 400 = 0 then
        Print("S25b progress ", ord, ",", i, " ms ", Runtime() - t0, "\n");
      fi;
    od;
  od;
  PrintBucket("r=1", b[1]);
  PrintBucket("r>=2", b[2]);
  Print("S25b examined=", examined,
        " excludedSelfCentralizing=", excluded,
        " bruteChecks=", bruteN,
        " bruteNoncentral=", bruteProper,
        " homChecks=", homN,
        " eaLatticeOK=", latticeOK,
        " ms=", Runtime() - t0, "\n");
  if examined <> Sum(expect) then ScreenFail("examined count"); fi;
  if b[1].groups = 0 or b[1].pairs = 0 then ScreenFail("no r=1 cases"); fi;
  if b[2].groups = 0 or b[2].pairs = 0 then ScreenFail("no r>=2 cases"); fi;
  if b[1].proper + b[2].proper = 0 then ScreenFail("action never nontrivial"); fi;
  if b[1].central + b[2].central = 0 then ScreenFail("no central modules"); fi;
  if excluded = 0 then ScreenFail("C>M hypothesis never excluded an M"); fi;
  if homN = 0 or bruteN = 0 or bruteProper = 0 then
    ScreenFail("missing independent Z1 checks");
  fi;
  if latticeOK = 0 then ScreenFail("missing EARank lattice check"); fi;
  if b[1].minSlack < 0 or b[2].minSlack < 0 then ScreenFail("negative slack"); fi;
  if BOUND_EXTRA <> 0 then
    ScreenFail("mutant claim was not rejected");
  fi;
  ScreenPass();
end;

RunScreen();
