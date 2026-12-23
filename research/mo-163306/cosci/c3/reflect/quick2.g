SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
F := GF(2);;
# regular rep of E=<a,b>, basis [1,a,b,ab], right action
Ra := PermutationMat((1,2)(3,4),4,F);; Rb := PermutationMat((1,3)(2,4),4,F);;
Heller := function(n)
  local Ma, Mb, m, rad, t, W, Phi, K, Fa, Fb, i, j, w, step;
  Ma := [[One(F)]]; Mb := [[One(F)]];
  for step in [1..n] do
    m := Length(Ma);
    rad := Concatenation(Ma - IdentityMat(m,F), Mb - IdentityMat(m,F));
    rad := Filtered(BaseMat(rad), x -> true);
    if Length(rad) = 0 then W := IdentityMat(m,F);
    else W := BaseSteinitzVectors(IdentityMat(m,F), rad).factorspace; fi;
    t := Length(W);
    Phi := [];
    for w in W do Append(Phi, [w, w*Ma, w*Mb, w*Ma*Mb]); od;
    K := NullspaceMat(Phi);
    Fa := DirectSumMat(List([1..t], i -> Ra)); Fb := DirectSumMat(List([1..t], i -> Rb));
    Ma := List(K, k -> SolutionMat(K, k*Fa)); Mb := List(K, k -> SolutionMat(K, k*Fb));
  od;
  return [Ma, Mb];
end;;
Coinv := function(gens) local d; d := Length(gens[1]);
  return d - RankMat(Concatenation(List(gens, g -> g - IdentityMat(d,F)))); end;;
Fix := function(gens) local d; d := Length(gens[1]);
  return Length(NullspaceMat(TransposedMat(Concatenation(List(gens, g -> TransposedMat(g - IdentityMat(d,F))))))); end;;
# fixed space: v with v*(g-1)=0 for all g
Fix := function(gens) local d; d := Length(gens[1]);
  return Length(NullspaceMat(TransposedMat(TransposedMat(Concatenation(List(gens, g -> TransposedMat(g - IdentityMat(d,F)))))))); end;;
FixV := function(gens) local d, big; d := Length(gens[1]);
  big := List([1..d], i -> Concatenation(List(gens, g -> (g - IdentityMat(d,F))[i])));
  return Length(NullspaceMat(big)); end;;
Ext2 := function(g)
  local d, pr, res, i, j, row, p, q;
  d := Length(g); pr := [];
  for i in [1..d] do for j in [i+1..d] do Add(pr, [i,j]); od; od;
  res := [];
  for i in [1..Length(pr)] do
    row := List(pr, pq -> g[pr[i][1]][pq[1]]*g[pr[i][2]][pq[2]] - g[pr[i][1]][pq[2]]*g[pr[i][2]][pq[1]]);
    Add(res, row);
  od;
  return res;
end;;
Jord := function(k) local J, i; J := IdentityMat(k,F); for i in [1..k-1] do J[i][i+1] := One(F); od; return J; end;;

Print("== H10: SG(128,696) Case-2 configuration with M~N ==\n");
P := SmallGroup(128,696);; FrP := FrattiniSubgroup(P);; NS := NormalSubgroups(P);;
Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,FrP));; Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));;
cnt := 0;;
for N in Ns do for M in Ms do
  if Size(ClosureGroup(M,N)) = Size(P) and IdGroup(M) = IdGroup(N) then
    cnt := cnt + 1;
    if cnt = 1 then Print("M=N=", IdGroup(M), " G=", List(Filtered(NS, U -> Index(P,U)=2 and IsSubset(U,N)), IdGroup), "\n"); fi;
  fi;
od; od;
Print("Case-2 M~N configurations in SG(128,696): ", cnt, "\n");

Print("== H2: Heller x Jordan screens ==\n");
for n in [0..5] do
  h := Heller(n); e := Length(h[1]);
  for k in [1..4] do
    J := Jord(k); Ik := IdentityMat(k,F); Ie := IdentityMat(e,F);
    A := KroneckerProduct(h[1], Ik); B := KroneckerProduct(h[2], Ik); C := KroneckerProduct(Ie, J);
    C2 := C^2;
    Mbar := [C2*A, B]; Mbar2 := [C2*A, C2*B];
    ci := Coinv([C]); cm := Coinv(Mbar); cm2 := Coinv(Mbar2);
    fx := List([A, B, A*B], v -> FixV([C, v])); co := List([A, B, A*B], v -> Coinv([C, v]));
    s := "";
    if Length(C) <= 24 then
      EC := Ext2(C); EA := Ext2(Mbar[1]); EB := Ext2(Mbar[2]); EB2 := Ext2(Mbar2[2]);
      s := Concatenation(" L2coinv c=", String(Coinv([EC])), " Mbar=", String(Coinv([EA, EB])), " Mbar2=", String(Coinv([EA, EB2])));
    fi;
    Print("n=", n, " k=", k, " dimU=", Length(C), " Uc=", ci, " UMbar=", cm, " UMbar2=", cm2,
          " (i):", ci = cm + 1, "/", ci = cm2 + 1, " fix<c,v>=", fx, " coinv<c,v>=", co, s, "\n");
  od;
od;
QUIT;

