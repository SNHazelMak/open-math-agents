# Explicit sigma-equivariant actions on (Z/4)^2 x (Z/2)^k and (Z/2)^{2m}.
# Build P = V rtimes <t,x,y> and compare coinvariants of M and N.
SizeScreen([2000, 16]);;

R4 := Integers mod 4;
R2 := Integers mod 2;

OrdMat := function(M)
  local A, k, n;
  n := Length(M);
  A := M; k := 1;
  while A <> IdentityMat(n, M[1][1]) and k < 32 do
    A := A * M;
    k := k + 1;
  od;
  if A <> IdentityMat(n, M[1][1]) then return 0; fi;
  return k;
end;

# sigma on (Z/4)^2: companion of x^2+x+1
S2 := [[0, 1], [3, 3]] * One(R4); # try both companions
Print("# ord [[0,1],[1,1]] ", OrdMat([[0, 1], [1, 1]] * One(R4)), "\n");
Print("# ord [[0,1],[3,3]] ", OrdMat([[0, 1], [3, 3]] * One(R4)), "\n");
Print("# ord F2 companion ", OrdMat([[0, 1], [1, 1]] * One(R2)), "\n");

# Build an abelian pc group from invariant factors and an auto from a matrix
# acting on a homogeneous module (all factors equal).
ApplyMat := function(V, gV, M)
  local n, imgs, i, j;
  n := Length(M);
  imgs := List([1..n], i -> Product([1..n], j -> gV[j] ^ Int(M[i][j])));
  return GroupHomomorphismByImages(V, V, gV, imgs);
end;

CoinvariantRank := function(V, autos)
  local sub, a, v;
  sub := TrivialSubgroup(V);
  for a in autos do
    for v in GeneratorsOfGroup(V) do
      sub := ClosureGroup(sub, v^-1 * Image(a, v));
    od;
  od;
  return Length(AbelianInvariants(V / sub));
end;

TryAction := function(tag, ords, mats)
  local V, gV, autos, a, Q, hom, P, embQ, embV, gensQ, t, x, y, D, M, N, inv;
  V := AbelianGroup(IsPcGroup, ords);
  gV := GeneratorsOfGroup(V);
  autos := [];
  for a in mats do
    Add(autos, ApplyMat(V, gV, a));
    if autos[Length(autos)] = fail then
      Print(tag, " auto fail\n");
      return;
    fi;
  od;
  if not ForAll([1..3], i -> ForAll([i..3], j -> autos[i] * autos[j] = autos[j] * autos[i])) then
    Print(tag, " not commuting orders ", List(autos, Order), "\n");
    return;
  fi;
  Q := AbelianGroup(IsPcGroup, List(autos, Order));
  # if an auto has order properly dividing the intended order, still use its order
  hom := GroupHomomorphismByImages(Q, Group(autos), GeneratorsOfGroup(Q), autos);
  if hom = fail then
    Print(tag, " hom fail orders ", List(autos, Order), "\n");
    return;
  fi;
  P := SemidirectProduct(Q, hom, V);
  embQ := Embedding(P, 1); embV := Embedding(P, 2);
  gensQ := GeneratorsOfGroup(Q);
  t := Image(embQ, gensQ[1]);
  x := Image(embQ, gensQ[2]);
  y := Image(embQ, gensQ[3]);
  D := Image(embV);
  M := ClosureGroup(D, [x, y]);
  N := ClosureGroup(D, t);
  inv := function(G)
    return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
            Exponent(G), Size(Omega(G, 2, 1)), NilpotencyClassOfGroup(G)];
  end;
  Print(tag, " |P|=", Size(P), " abP=", AbelianInvariants(P),
        " cl=", NilpotencyClassOfGroup(P),
        " M=", inv(M), " N=", inv(N),
        " same=", inv(M) = inv(N), "\n");
end;

# Equivariant data on (Z/4)^2. sigma = [[0,1],[3,3]] if order 3.
# Centralizer of sigma is polynomials in sigma. Search small polynomials for tau, alpha.
LinComb := function(a, b, I, S)
  local M, r, c;
  M := NullMat(2, 2, R4);
  for r in [1, 2] do
    for c in [1, 2] do
      M[r][c] := (a * Int(I[r][c]) + b * Int(S[r][c])) * One(R4);
    od;
  od;
  return M;
end;

PolySearch := function()
  local S, I, polys, tau, alpha, beta, k, a, b, ords;
  S := [[0, 1], [3, 3]] * One(R4);
  I := IdentityMat(2, R4);
  Print("# using sigma order ", OrdMat(S), "\n");
  polys := [];
  ords := [];
  for a in [0..3] do
    for b in [0..3] do
      Add(polys, LinComb(a, b, I, S));
      Add(ords, OrdMat(polys[Length(polys)]));
    od;
  od;
  Print("# poly orders ", ords, "\n");
  k := 0;
  for tau in polys do
    if not (OrdMat(tau) in [2, 4]) then continue; fi;
    for alpha in polys do
      if OrdMat(alpha) <> 2 then continue; fi;
      beta := S^-1 * alpha * S;
      if OrdMat(beta) <> 2 then continue; fi;
      if alpha * beta <> beta * alpha then continue; fi;
      if alpha = beta or alpha = I then continue; fi;
      k := k + 1;
      if k > 8 then
        Print("# poly tries capped ", k, "\n");
        return;
      fi;
      TryAction(Concatenation("P", String(k)), [4, 4], [tau, alpha, beta]);
    od;
  od;
  Print("# poly tries ", k, "\n");
end;

Print("MAT start\n");
PolySearch();
Print("MAT done\n");
QUIT;
