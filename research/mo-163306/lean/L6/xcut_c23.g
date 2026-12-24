SizeScreen([4000,24]);
cdim := function(G, n)
  local gens;
  gens := GeneratorsOfGroup(G);
  return RankMat(Concatenation(List(gens, g -> TransposedMat(g - IdentityMat(n, GF(2))))));
end;
ok := function(Q, n)
  local S, lg;
  lg := Log(Size(Q),2);
  if cdim(Q,n) <> lg+1 then return false; fi;
  for S in List(ConjugacyClassesSubgroups(Q), Representative) do
    if Size(S) > 1 and cdim(S,n) < Log(Size(S),2)+1 then return false; fi;
  od;
  return true;
end;
# shear model V = A(+)Z, A=F2^4, Z=F2^2, g_phi = [[I4,0],[phi,I2]] acting on columns
F := GF(16); w := PrimitiveRoot(F); B := Basis(F);
mulmat := c -> List([0..3], j -> Coefficients(B, c*w^j));   # rows = images of basis
phi := function(c) local M; M := TransposedMat(mulmat(c)); return M{[1,2]}; end; # 2x4
mk := function(c) local M, P, i, j;
  M := IdentityMat(6, GF(2)); M := MutableCopyMat(M); P := phi(c);
  for i in [1,2] do for j in [1..4] do M[4+i][j] := P[i][j]; od; od; return M; end;
cnt := 0;
for tr in Combinations([0..14], 3) do
  c := List(tr, k -> w^k);
  if not IsZero(Sum(c)) and not ForAny(Combinations(c,2), p -> IsZero(p[1]+p[2])) then
    Q := Group(List(c, mk));
    if Size(Q) = 8 and ok(Q,6) then cnt := cnt+1; if cnt=1 then Print("C2^3 model: ", IdGroup(Q), " exps ", tr, "\n"); fi; fi;
  fi;
od;
Print("C2^3 models found: ", cnt, "\n");
QUIT;
