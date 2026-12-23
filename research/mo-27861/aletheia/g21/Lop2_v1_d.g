Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Independent random test of module lemmas (3) and (4):
# for a submodule L of R^s (R = F_p[C_p^m] regular), with r = dim L^W,
# h = dim H^1(W,L): k >= r + (r-h)(p^m-1); J^{p-1}L=0 => h>=r, h>r if m>=2.
RegMats := function(p, m)
  local W, els, mats, g, q;
  q := GF(p);
  W := ElementaryAbelianGroup(p^m);
  els := AsList(W);
  mats := List(GeneratorsOfGroup(W), g -> PermutationMat(Permutation(g, els, OnRight), Length(els), q));
  return mats;
end;
# build the linear system properly: u (1 x km) times block matrix (km x cols)
VZ1 := function(gens, p)
  local m, k, q, I, X, N, blocks, i, j, col, M;
  m := Length(gens); k := Length(gens[1]); q := GF(p); I := IdentityMat(k, q);
  X := List(gens, g -> g - I); N := List(X, x -> x^(p-1));
  blocks := [];
  for i in [1..m] do
    col := List([1..m], t -> NullMat(k, k, q)); col[i] := N[i]; Add(blocks, col);
    for j in [i+1..m] do
      col := List([1..m], t -> NullMat(k, k, q)); col[i] := X[j]; col[j] := -X[i]; Add(blocks, col);
    od;
  od;
  # M has rows indexed by (t, row of v_t), columns by (block, column)
  M := List([1..k*m], x -> []);
  for col in blocks do
    for i in [1..m] do
      for j in [1..k] do
        Append(M[(i-1)*k+j], col[i][j]);
      od;
    od;
  od;
  return k*m - RankMat(M);
end;
VTest := function(p, m, s, nvec, trials)
  local q, R, gens, big, t, vecs, sub, Lg, k, r, h, I, X, z, short, mon, viol, ct, stat;
  q := GF(p); R := RegMats(p, m);
  gens := List(R, g -> DirectSumMat(List([1..s], i -> g)));
  viol := 0; ct := 0; stat := [0,0,0];
  for t in [1..trials] do
    vecs := List([1..nvec], i -> Random(q^(Length(gens[1]))));
    # sometimes push into augmentation powers to vary modules
    if t mod 3 = 0 then vecs := List(vecs, v -> v * Product(List([1..Random([1..p])], i -> Random(gens) - One(gens[1])))); fi;
    if ForAll(vecs, IsZero) then continue; fi;
    sub := MTX.SubGModule(GModuleByMats(gens, q), vecs);
    if Length(sub) = 0 then continue; fi;
    Lg := MTX.Generators(MTX.InducedActionSubmodule(GModuleByMats(gens, q), sub));
    k := Length(Lg[1]); I := IdentityMat(k, q);
    X := List(Lg, g -> g - I);
    r := k - RankMat(Concatenation(List(X, TransposedMat)));
    z := VZ1(Lg, p);
    h := z - (k - r);
    ct := ct + 1;
    if k < r + (r - h)*(p^m - 1) then viol := viol + 1; Print("VIOL3 ", [p,m,s,k,r,h], "\n"); fi;
    short := ForAll(UnorderedTuples([1..m], p-1), tu -> IsZero(Product(List(tu, i -> X[i]))));
    if short then
      stat[1] := stat[1] + 1;
      if h < r or (m >= 2 and h = r) then viol := viol + 1; Print("VIOL4 ", [p,m,s,k,r,h], "\n"); fi;
    fi;
    if h < r then stat[2] := stat[2] + 1; fi;
    if h = r then stat[3] := stat[3] + 1; fi;
  od;
  Print("MODTEST ", [p,m,s,nvec,trials], " tested=", ct, " short=", stat[1], " h<r=", stat[2], " h=r=", stat[3], " viol=", viol, "\n");
end;
# sanity: regular module R itself (h=0, r=1), trivial module.
VTest(3,1,1,1,40); VTest(3,1,2,2,40);
VTest(3,2,1,1,200); VTest(3,2,1,2,200); VTest(3,2,2,2,150); VTest(3,2,2,3,150);
VTest(3,3,1,1,60); VTest(3,3,1,2,60);
VTest(5,2,1,1,100); VTest(5,2,1,2,100);
Print("COMPLETE\n");
QUIT_GAP(0);
