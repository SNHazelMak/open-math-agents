# s1.g : search Y = E.Q (E = F2^8 faithful Q-module, |Q| = 8, any extension class) having
# a C4-kernel Da with [E Da : Da] = 2 and a C2^2-kernel Db with E Db = Y and Da ~ Db (planeStrict shape, K_Y = E).
SizeScreen([4000,24]);
LoadPackage("autpgrp");;
ROOT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";
Read(Concatenation(ROOT, "aletheia/r2_yes/amalgam.g"));;
F := GF(2);;
PermMod := function(Q, H)
  local cos, gens, mats;
  cos := RightCosets(Q, H); gens := Pcgs(Q);
  mats := List(gens, g -> PermutationMat(PermList(List(cos, c -> Position(cos, c*g))), Length(cos), F));
  return GModuleByMats(mats, F);
end;
Pool := function(Q)
  local pool, H, V, U, W, add;
  pool := [];
  add := function(W)
    if W.dimension = 0 or W.dimension > 8 then return; fi;
    if not MTX.IsIndecomposable(W) then return; fi;
    if ForAny(pool, X -> X.dimension = W.dimension and MTX.IsomorphismModules(X, W) <> fail) then return; fi;
    Add(pool, W);
  end;
  for H in List(ConjugacyClassesSubgroups(Q), Representative) do
    V := PermMod(Q, H);
    for U in MTX.BasesSubmodules(V) do
      if Length(U) > 0 then add(MTX.InducedActionSubmodule(V, U)); fi;
      if Length(U) < V.dimension then add(MTX.InducedActionFactorModule(V, U)); fi;
    od;
  od;
  return pool;
end;
DirSum := function(Q, L)
  local n, mats, i, M, off, W;
  n := Sum(L, W -> W.dimension);
  mats := [];
  for i in [1..Length(Pcgs(Q))] do
    M := NullMat(n, n, F); off := 0;
    for W in L do
      M{[off+1..off+W.dimension]}{[off+1..off+W.dimension]} := W.generators[i];
      off := off + W.dimension;
    od;
    Add(mats, M);
  od;
  return GModuleByMats(mats, F);
end;
Faithful := function(Q, V)
  local hom;
  hom := GroupHomomorphismByImagesNC(Q, Group(V.generators), AsList(Pcgs(Q)), V.generators);
  return Size(Kernel(hom)) = 1;
end;
CoinvDim := function(V)
  local rows, g;
  rows := Concatenation(List(V.generators, g -> g - IdentityMat(V.dimension, F)));
  return V.dimension - RankMat(rows);
end;
Multisets := function(pool, total)
  local out, rec2;
  out := [];
  rec2 := function(start, rem, acc)
    local i;
    if rem = 0 then Add(out, ShallowCopy(acc)); return; fi;
    for i in [start..Length(pool)] do
      if pool[i].dimension <= rem then Add(acc, i); rec2(i, rem - pool[i].dimension, acc); Remove(acc); fi;
    od;
  end;
  rec2(1, total, []);
  return out;
end;
Cheap := G -> [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)), Exponent(G),
               Number(G, x -> x^2 = One(G)), RankPGroup(G)];
HITS := []; NDIAG := 0;
V4Plane := function(Y, E)
  local phi, V, pc, r, eimg, WE, out, S, B, ker;
  phi := NaturalHomomorphismByNormalSubgroup(Y, FrattiniSubgroup(Y));
  V := Image(phi); pc := Pcgs(V); r := Length(pc);
  eimg := List(GeneratorsOfGroup(E), e -> ExponentsOfPcElement(pc, Image(phi, e)) * One(F));
  out := [];
  for S in Subspaces(F^r, 2) do
    B := BasisVectors(Basis(S));
    if RankMat(List(eimg, v -> [v*B[1], v*B[2]])) = 2 then
      ker := Filtered(pc, x -> ExponentsOfPcElement(pc, x)*One(F)*B[1] = Zero(F) and ExponentsOfPcElement(pc, x)*One(F)*B[2] = Zero(F));
      ker := Subgroup(V, List(NullspaceMat(TransposedMat(B)), v -> Product([1..r], i -> pc[i]^IntFFE(v[i]))));
      Add(out, PreImage(phi, ker));
    fi;
  od;
  return out;
end;
TestY := function(tag, Y, E)
  local Las, Lbs, ia, ib, Da, Db, nIso, iso;
  Las := Filtered(AmC4Kernels(Y), Da -> Index(Y, ClosureGroup(Da, E)) = 2);
  if Las = [] then return [0,-1,0,0]; fi;
  Lbs := V4Plane(Y, E);
  if Las = [] or Lbs = [] then return [Length(Las), Length(Lbs), 0, 0]; fi;
  ia := List(Las, Cheap); ib := List(Lbs, Cheap);
  NDIAG := NDIAG + 1; if NDIAG <= 4 then Print("DIAG ", tag, " A:", Collected(ia), "\n B:", Collected(ib), "\n"); fi;
  nIso := 0;
  for Da in [1..Length(Las)] do for Db in [1..Length(Lbs)] do
    if ia[Da] = ib[Db] then
      nIso := nIso + 1;
      iso := IsomorphismGroups(Lbs[Db], Las[Da]);
      if iso <> fail then
        Print("HIT ", tag, " Da#", Da, " Db#", Db, "\n");
        Add(HITS, rec(tag := tag, Y := Y, E := E, Da := Las[Da], Db := Lbs[Db]));
        return [Length(Las), Length(Lbs), nIso, 1];
      fi;
    fi;
  od; od;
  return [Length(Las), Length(Lbs), nIso, 0];
end;
RunQ := function(qid, tcap, maxCls)
  local Q, pool, ms, m, V, tc, Z, dimH, cls, c, ext, Y, E, t0, res, st, k, basis, cocs, nY;
  t0 := Runtime();
  Q := SmallGroup(8, qid);
  pool := Pool(Q);
  Print("# Q=", qid, " pool dims ", List(pool, W -> W.dimension), "\n");
  ms := Filtered(Multisets(pool, 8), m -> Faithful(Q, DirSum(Q, pool{m})) and CoinvDim(DirSum(Q, pool{m})) >= 2);
  Print("# modules ", Length(ms), "\n"); ms := Shuffle(ms);
  st := rec(Y := 0, haveA := 0, haveB := 0, both := 0, cand := 0, hit := 0);
  for m in ms do
    V := DirSum(Q, pool{m});
    tc := TwoCohomology(Q, V);
    dimH := Dimension(Image(tc.cohom));
    basis := Basis(Image(tc.cohom));
    if dimH <= Log(maxCls, 2) then cocs := Elements(Image(tc.cohom));
    else cocs := Concatenation([Zero(Image(tc.cohom))], List([1..maxCls-1], i -> Random(Image(tc.cohom)))); fi;
    for c in cocs do
      ext := Extension(Q, V, PreImagesRepresentative(tc.cohom, c));
      Y := ext; 
      E := Subgroup(Y, Pcgs(Y){[4..Length(Pcgs(Y))]}); if not (IsNormal(Y,E) and IsAbelian(E) and Size(E)=256) then Print("BADE\n"); fi;
      nY := Size(Y);
      st.Y := st.Y + 1;
      res := TestY(Concatenation("Q", String(qid), "_m", String(m), "_c", String(Position(cocs, c))), Y, E);
      if res[1] > 0 then st.haveA := st.haveA + 1; fi;
      if res[2] > 0 then st.haveB := st.haveB + 1; fi;
      if res[1] > 0 and res[2] > 0 then st.both := st.both + 1; fi;
      st.cand := st.cand + res[3]; st.hit := st.hit + res[4];
      if st.Y mod 10 = 0 then Print("PROG ", st.Y, " ", st.both, " ", st.cand, " ", st.hit, "\n"); fi;
      if Runtime() - t0 > tcap then Print("# time cap Q", qid, " ", st, "\n"); return st; fi;
    od;
  od;
  Print("# done Q", qid, " ", st, " ms ", Runtime() - t0, "\n");
  return st;
end;





