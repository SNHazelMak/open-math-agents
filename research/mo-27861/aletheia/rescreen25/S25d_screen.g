Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

FREenessRank := function(p, d, mat)
  return RankMat(mat - IdentityMat(d, GF(p)));
end;

JordanBlock := function(p, n)
  local a, i, z;
  a := IdentityMat(n, GF(p));
  for i in [1..n-1] do a[i][i+1] := Z(p)^0; od;
  return ImmutableMatrix(GF(p), a);
end;

MakeModule := function(V, p, d, blockn, blockcopy)
  local i, n, gens, used, I, J, a, b;
  n := Length(Pcgs(V));
  gens := List([1..n], i -> IdentityMat(d, GF(p)));
  used := 0;
  J := JordanBlock(p, blockn);
  for i in [1..blockcopy] do
    for a in [1..blockn] do
      for b in [1..blockn] do
        gens[1][used+a][used+b] := J[a][b];
      od;
    od;
    used := used + blockn;
  od;
  return GModuleByMats(gens, GF(p));
end;

ElementWord := function(pcgs, g)
  local e, w, i, j;
  e := ExponentsOfPcElement(pcgs, g);
  w := [];
  for i in [1..Length(e)] do
    for j in [1..e[i]] do Add(w,i); od;
  od;
  return w;
end;

EvalDerivation := function(word, vals, mats)
  local c, d, g;
  d := Length(vals[1]);
  c := 0 * [1..d];
  for g in word do c := c*mats[g] + vals[g]; od;
  return c;
end;

HOneDim := function(V, M)
  local pcgs, m, d, nv, zero, rels, i, j, w, columns, q, k, vals, E,
        zd, b, e, valRows;
  pcgs := Pcgs(V);
  m := Length(pcgs);
  d := M.dimension;
  nv := m*d;
  zero := List([1..d], i -> Zero(M.field));
  rels := [];
  for i in [1..m] do
    w := List([1..RelativeOrders(pcgs)[i]], j -> i);
    Add(rels, [w, ElementWord(pcgs, pcgs[i]^RelativeOrders(pcgs)[i])]);
    for j in [1..i-1] do
      Add(rels, [[i,j], Concatenation([j], ElementWord(pcgs,pcgs[i]^pcgs[j]))]);
    od;
  od;
  columns := [];
  for k in [1..nv] do
    vals := List([1..m], i -> ShallowCopy(zero));
    vals[QuoInt(k-1,d)+1][((k-1) mod d)+1] := One(M.field);
    columns[k] := Concatenation(List(rels, r ->
      EvalDerivation(r[1],vals,M.generators)-EvalDerivation(r[2],vals,M.generators)));
  od;
  E := List([1..Length(rels)*d], q -> List([1..nv], k -> columns[k][q]));
  zd := nv-RankMat(E);
  b := [];
  for k in [1..d] do
    e := ShallowCopy(zero); e[k] := One(M.field);
    vals := List(M.generators, a -> e*a-e);
    Add(b, Concatenation(vals));
  od;
  return zd-RankMat(b);
end;

FixedSpace := function(M)
  local A, d, I, x, r, row;
  d := M.dimension;
  I := IdentityMat(d,M.field);
  A := [];
  for r in [1..d] do
    row := [];
    for x in M.generators do Append(row,(x-I)[r]); od;
    Add(A,row);
  od;
  return NullspaceMat(A);
end;

ActionMatrix := function(V,M,g)
  local e, a, i;
  e := ExponentsOfPcElement(Pcgs(V),g);
  a := IdentityMat(M.dimension,M.field);
  for i in [1..Length(e)] do a := a*M.generators[i]^e[i]; od;
  return a;
end;

EmbedScalarCocycle := function(beta, s)
  return Concatenation(List(beta, x -> x*s));
end;

AllBetaClasses := function(C)
  local v, old, b, a, p;
  v := [C.zero];
  p := C.prime;
  for b in C.cohomology do
    old := ShallowCopy(v);
    v := Concatenation(List(old,x->List(Elements(GF(p)),a->x+a*b)));
  od;
  return Filtered(v,x->x<>C.zero);
end;

RunsForModule := function(V,p,d,blockn,blockcopy,bT,betas,mutant)
  local M, hm, S, C, beta, pics, H, iso, phi, E, epc, epcgens, egens, N,
        pre, rank, ng, isoVG, A, splitCount, hgen;
  M := MakeModule(V,p,d,blockn,blockcopy);
  hm := HOneDim(V,M);
  S := FixedSpace(M);
  C := TwoCohomologyGeneric(V,M);
  splitCount := 0;
  if Length(betas)>0 then
    for beta in betas do
      pics := List(S, s -> EmbedScalarCocycle(beta,s));
      if Length(pics)=0 then
        rank := 0;
      else
        rank := RankMat(Concatenation(C.coboundaries,pics))-Length(C.coboundaries);
      fi;
      if mutant then
        if rank > hm-1 then
          ScreenFail("S25d MUTANT: rank exceeds h1-1 in a concrete module");
        fi;
      else
        if rank > hm then ScreenFail("S25d rank bound violated"); fi;
      fi;
      if rank=hm and Length(S)>0 then
        E := FpGroupCocycle(bT,beta,true);
        egens := GeneratorsOfGroup(E);
        iso := IsomorphismPcGroup(E);
        epc := Image(iso);
        epcgens := List(egens,x->Image(iso,x));
        ng := Length(GeneratorsOfGroup(bT.group));
        N := Subgroup(epc,epcgens{[ng+1..Length(epcgens)]});
        phi := GroupHomomorphismByImages(epc,bT.group,epcgens,
          Concatenation(GeneratorsOfGroup(bT.group),
            List([ng+1..Length(epcgens)],i->One(bT.group))));
        isoVG := IsomorphismGroups(V,bT.group);
        for H in Filtered(AllSubgroups(V),h->Size(h)=p) do
          pre := PreImage(phi,Image(isoVG,H));
          if Length(ComplementClassesRepresentativesEA(pre,N))>0 then
            splitCount := splitCount+1;
            hgen := First(Elements(H),x->x<>One(H));
            A := ActionMatrix(V,M,hgen);
            if A^p<>IdentityMat(d,GF(p)) or
                p*FREenessRank(p,d,A)<>d*(p-1) then
              ScreenFail("S25d equal-rank splitting conclusion violated");
            fi;
          fi;
        od;
      fi;
    od;
  fi;
  return splitCount;
end;

SplitHypotheses := 0;
ModulesTried := 0;
CasesTried := 0;
for p in [2,3] do
  for e in [2,3,4] do
    for V in AllSmallGroups(p^e) do
      T := GModuleByMats(List(Pcgs(V),x->IdentityMat(1,GF(p))),GF(p));
      CT := TwoCohomologyGeneric(V,T);
      betas := AllBetaClasses(CT);
      specs := [ [1,1,0], [2,1,0], [6,1,0],
                 [2,2,1], [3,2,1], [4,2,2], [6,2,3] ];
      if p=3 then
        Append(specs, [ [3,3,1], [5,3,1], [6,3,2] ]);
      fi;
      for spec in specs do
        SplitHypotheses := SplitHypotheses +
          RunsForModule(V,p,spec[1],spec[2],spec[3],CT,betas,false);
        ModulesTried := ModulesTried+1;
      od;
      CasesTried := CasesTried+1;
    od;
  od;
od;
if ModulesTried<200 or SplitHypotheses=0 then
  ScreenFail("S25d screen coverage or equal-rank split hypothesis absent");
fi;
ScreenPass();
