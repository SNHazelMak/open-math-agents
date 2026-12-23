# sigma-equivariant Route A probe: split P = D rtimes (C4 x C2^2)
# with an order-3 auto cycling the three lines. Prints cheap M/N comparison.
SizeScreen([8000, 24]);;

OrdMat := function(M)
  local A, k, n, I;
  n := Length(M);
  I := IdentityMat(n, M[1][1]);
  A := M; k := 1;
  while A <> I and k < 32 do A := A * M; k := k + 1; od;
  if A <> I then return 0; fi;
  return k;
end;

# --- (Z/4)^3 : enumerate commutant of the 3-cycle, then a 512-element X family ---
R4 := Integers mod 4;
S4 := [[0, 1, 0], [0, 0, 1], [1, 0, 0]] * One(R4); # e1->e2->e3->e1 if rows act on the right? 
# We use column convention consistently: images are columns, action v |-> M*v.
# S * e1 = e2, S * e2 = e3, S * e3 = e1.
S4 := [[0, 0, 1], [1, 0, 0], [0, 1, 0]] * One(R4);
Print("# S4^3=I ", S4^3 = IdentityMat(3, One(R4)), " ord ", OrdMat(S4), "\n");

Polys := function(R, S)
  local a, b, c, out, I, M;
  I := IdentityMat(3, One(R));
  out := [];
  for a in R do for b in R do for c in R do
    M := a * I + b * S + c * S^2;
    Add(out, M);
  od; od; od;
  return out;
end;

Ts := Filtered(Polys(R4, S4), M -> OrdMat(M) = 4);
Print("# T order 4 in commutant of S over Z/4: ", Length(Ts), "\n");

# X family: I + 2 A for A over F2, and also the even-sign Klein times those.
A2 := [[-1, 0, 0], [0, -1, 0], [0, 0, 1]] * One(R4); # invert first two
# verify Klein orbit
A23 := S4 * A2 * S4^-1;
A31 := S4 * A23 * S4^-1;
Print("# Klein orbit ", OrdMat(A2), " ", A23 = S4 * A2 * S4^-1, " prod ", A2 * A23 = A31, "\n");

Mats2 := [];
for a in [0, 1] do for b in [0, 1] do for c in [0, 1] do
  for d in [0, 1] do for e in [0, 1] do for f in [0, 1] do
    for g in [0, 1] do for h in [0, 1] do for i in [0, 1] do
      Add(Mats2, [[a, b, c], [d, e, f], [g, h, i]] * One(R4));
    od; od; od;
  od; od; od;
od; od; od;

Hits := [];
for T in Ts do
  for A in Mats2 do
    X := IdentityMat(3, One(R4)) + 2 * A;
    if OrdMat(X) <> 2 then continue; fi;
    if X * T <> T * X then continue; fi;
    Y := S4 * X * S4^-1;
    if Y = X then continue; fi;
    if X * Y <> Y * X then continue; fi;
    if OrdMat(Y) <> 2 then continue; fi;
    if S4 * Y * S4^-1 <> X * Y then continue; fi;
    if X * Y = IdentityMat(3, One(R4)) then continue; fi;
    Add(Hits, [T, X]);
    if Length(Hits) >= 30 then break; fi;
  od;
  if Length(Hits) >= 30 then break; fi;
od;
Print("# unipotent hits ", Length(Hits), "\n");

# also search X in the Klein coset: A2 * (I+2A)
HitsK := [];
for T in Ts do
  if Length(HitsK) >= 20 then break; fi;
  for A in Mats2 do
    X := A2 * (IdentityMat(3, One(R4)) + 2 * A);
    if OrdMat(X) <> 2 then continue; fi;
    if X * T <> T * X then continue; fi;
    Y := S4 * X * S4^-1;
    if Y = X or X * Y <> Y * X then continue; fi;
    if S4 * Y * S4^-1 <> X * Y then continue; fi;
    Add(HitsK, [T, X]);
    if Length(HitsK) >= 20 then break; fi;
  od;
od;
Print("# Klein-coset hits ", Length(HitsK), "\n");

BuildSplit := function(mod, gensOrd, T, X, tag)
  local R, S, Y, V, gV, n, autos, M, imgs, phi, Q, gQ, hom, P, i;
  R := Integers mod mod;
  S := T[1][1] * 0; # dummy
  n := Length(T);
  Y := fail;
  V := AbelianGroup(IsPcGroup, List([1..n], i -> gensOrd));
  gV := GeneratorsOfGroup(V);
  autos := [];
  for M in [T, X] do
    imgs := List([1..n], i -> Product([1..n], j -> gV[j] ^ Int(M[j][i])));
    phi := GroupHomomorphismByImages(V, V, gV, imgs);
    if phi = fail then Print("# ", tag, " auto fail\n"); return fail; fi;
    Add(autos, phi);
  od;
  # third auto Y = S X S^-1 computed as the conjugate matrix, passed separately? rebuild from X conjugated.
  return [V, autos];
end;

# Build using three matrices T,X,Y with Y computed.
Build3 := function(mod, ords, mats, tag)
  local n, V, gV, autos, M, imgs, phi, Q, gQ, hom, P, i;
  n := Length(mats[1]);
  V := AbelianGroup(IsPcGroup, List([1..n], i -> mod));
  gV := GeneratorsOfGroup(V);
  autos := [];
  for M in mats do
    imgs := List([1..n], i -> Product([1..n], j -> gV[j] ^ Int(M[j][i])));
    phi := GroupHomomorphismByImagesNC(V, V, gV, imgs);
    if not IsBijective(phi) then Print("# ", tag, " not bijective\n"); return fail; fi;
    Add(autos, phi);
  od;
  if Order(autos[1]) > 4 or Order(autos[2]) > 2 then
    Print("# ", tag, " bad orders ", List(autos, Order), "\n");
  fi;
  Q := AbelianGroup(IsPcGroup, ords);
  gQ := GeneratorsOfGroup(Q);
  hom := GroupHomomorphismByImages(Q, Group(autos), gQ, autos);
  if hom = fail then Print("# ", tag, " Q hom fail auto-orders ", List(autos, Order), "\n"); return fail; fi;
  P := SemidirectProduct(Q, hom, V);
  return P;
end;

CheapPair := function(P, tag)
  local D, embQ, embV, Q, t, x, y, M, N, G1, G2, G3, inv, cmp;
  if P = fail then return; fi;
  # SemidirectProduct(Q, hom, V): embedding 1 is Q, embedding 2 is V.
  embQ := Embedding(P, 1); embV := Embedding(P, 2);
  Q := Image(embQ);
  D := Image(embV);
  t := Image(embQ, GeneratorsOfGroup(Source(embQ))[1]);
  x := Image(embQ, GeneratorsOfGroup(Source(embQ))[2]);
  # third generator may be absent if we only passed two autos. Handle both.
  if Length(GeneratorsOfGroup(Source(embQ))) < 3 then
    Print("# ", tag, " |P|=", Size(P), " only 2 operators\n"); return;
  fi;
  y := Image(embQ, GeneratorsOfGroup(Source(embQ))[3]);
  M := ClosureGroup(D, [x, y]);
  N := ClosureGroup(D, [t]);
  G1 := ClosureGroup(N, [x]);
  G2 := ClosureGroup(N, [y]);
  G3 := ClosureGroup(N, [x * y]);
  inv := function(H)
    return [AbelianInvariants(H), Size(DerivedSubgroup(H)), Size(Centre(H)),
            Exponent(H), RankPGroup(H), NilpotencyClassOfGroup(H),
            Size(Omega(H, 2, 1)), AbelianInvariants(DerivedSubgroup(H))];
  end;
  cmp := function(A, B) return Number([1..Length(A)], i -> A[i] = B[i]); end;
  Print("PAIR ", tag, " |P|=", Size(P), " abP=", AbelianInvariants(P),
        " classP=", NilpotencyClassOfGroup(P),
        " MN ", cmp(inv(M), inv(N)), "/8 ",
        " G ", cmp(inv(G1), inv(G2)), ",", cmp(inv(G1), inv(G3)), ",", cmp(inv(G2), inv(G3)),
        "\n  M ", inv(M), "\n  N ", inv(N), "\n");
end;

if Length(Hits) > 0 then
  T := Hits[1][1]; X := Hits[1][2];
  Y := S4 * X * S4^-1;
  Print("# sample hit ord T ", OrdMat(T), " X ", OrdMat(X), "\n");
  P := Build3(4, [4, 2, 2], [T, X, Y], "z4hit");
  CheapPair(P, "z4hit");
fi;
if Length(HitsK) > 0 then
  T := HitsK[1][1]; X := HitsK[1][2];
  Y := S4 * X * S4^-1;
  P := Build3(4, [4, 2, 2], [T, X, Y], "z4klein");
  CheapPair(P, "z4klein");
fi;

# --- elementary F2^9 = F3 (trivial) + 3 copies of the irrep, T order 4 on F3 ---
F2 := GF(2);
# basis: f1,f2,f3 fixed; then (u1,v1),(u2,v2),(u3,v3) with sigma: ui->vi, vi->ui+vi, fi->fi
# sigma matrix 9x9
Z2 := Zero(F2); O2 := One(F2);
Sigma9 := NullMat(9, 9, F2);
Sigma9[1][1] := O2; Sigma9[2][2] := O2; Sigma9[3][3] := O2;
# copy i (i=0,1,2) occupies rows 4+2i, 5+2i
Sigma9{[4, 5]}{[4, 5]} := [[Z2, O2], [O2, O2]] * O2;
Sigma9{[6, 7]}{[6, 7]} := [[Z2, O2], [O2, O2]] * O2;
Sigma9{[8, 9]}{[8, 9]} := [[Z2, O2], [O2, O2]] * O2;
# WAIT: if columns are images, sigma(u)=v means column of u has 1 at v.
# basis index: 1,2,3 fixed; 4=u1,5=v1,6=u2,7=v2,8=u3,9=v3
# sigma(u1)=v1: column 4 has 1 at row 5
# sigma(v1)=u1+v1: column 5 has 1 at rows 4 and 5
Sigma9 := NullMat(9, 9, F2);
Sigma9[1][1] := O2; Sigma9[2][2] := O2; Sigma9[3][3] := O2;
Sigma9[5][4] := O2; Sigma9[4][5] := O2; Sigma9[5][5] := O2;
Sigma9[7][6] := O2; Sigma9[6][7] := O2; Sigma9[7][7] := O2;
Sigma9[9][8] := O2; Sigma9[8][9] := O2; Sigma9[9][9] := O2;
Print("# sigma9 ord ", OrdMat(Sigma9), "\n");

# T: order 4 on the fixed F3, id on W. A standard order-4 element of GL(3,2):
# the companion-like unipotent Jordan block of size 3: (I+N), N e1=0, N e2=e1, N e3=e2.
# (I+N)^2 = I+N^2 <> I, (I+N)^4 = I.
TN := NullMat(3, 3, F2);
TN[1][2] := O2; TN[2][3] := O2; # column convention N*e2=e1, N*e3=e2
TI := IdentityMat(3, F2) + TN;
Print("# ord TI ", OrdMat(TI), "\n");
T9 := IdentityMat(9, F2);
T9{[1..3]}{[1..3]} := TI;

# X that commutes with T, order 2, moved by sigma.
# T acts only on F and as id on W, so commuting with T means the F-block of X preserves the flag of T
# and there is no W->F component? Let's compute centralizer dimension later; first try X that
# swaps two irrep copies in a sigma-twisted way and acts as an involution on F commuting with TI.
# Involutions in GL(3,2) commuting with TI: search  the 168 is small — enumerate GL(3,2).
GL3 := GL(3, 2);
elts := Elements(GL3);
C2 := Filtered(elts, A -> OrdMat(A) = 2 and A * TI = TI * A);
Print("# involutions in GL(3,2) commuting with TI: ", Length(C2), "\n");
# order 4 elements
C4 := Filtered(elts, A -> OrdMat(A) = 4);
Print("# order 4 in GL(3,2): ", Length(C4), "\n");

# Build X that permutes the three irrep copies by a shear and acts as id on F.
# Permutation of copies is moved by sigma (sigma acts inside copies, not by permuting them).
# sigma does not permute copies; it acts inside each. So conjugation by sigma does not permute copies.
# An operator that is "the same" on each copy is fixed by sigma. To be moved, X must treat copies differently
# OR mix a copy with the fixed space.
# Try X: identity on copies 2,3 and on f2,f3; act as the irrep's unique involution? The irrep GL_{F2}(irrep)
# commuting... Let me take X sending u1->u1+f1, v1->v1+f1 (a shear into the fixed space), and something on F
# so that X^2=1 and the sigma-conjugates commute.
# X(u1)=u1+f1, X(v1)=v1+f1, X(fi)=fi, X on other copies = id.
# Then X^2(u1)=X(u1+f1)=u1+f1+f1=u1. Order 2.
# Y=sigma X sigma^-1: sigma^-1(u1)=? sigma(u1)=v1, sigma(v1)=u1+v1, sigma^2(u1)=u1+v1, sigma^2(v1)=u1, sigma^3=id.
# sigma^-1 = sigma^2: sigma^-1(u1)=u1+v1, sigma^-1(v1)=u1.
# Compute Y = sigma X sigma^-1 on u1:
# sigma^-1(u1)=u1+v1, X(u1+v1)=u1+f1+v1+f1=u1+v1, sigma(u1+v1)=v1+(u1+v1)=u1. So Y(u1)=u1. Hmm not moved on u1.
# Let me compute properly in the script below.

Apply := function(M, v) return M * v; end;
# column vectors
e := List([1..9], i -> IdentityMat(9, F2)[i]); # rows; use transposed standard basis as columns
Basis := IdentityMat(9, F2);
Col := function(i) return Basis{[1..9]}[i]; end; # this is a row. Use List
Col := function(i)
  local v; v := List([1..9], j -> Z2); v[i] := O2; return v;
end;
# GAP matrices act on the left on row vectors if we use v*M, or on columns as M*v (column = list).
# Our Sigma9 was defined for column action M*v. In GAP, matrices act on the right on row vectors by default
# in some functions. We'll use M * TransposedMat([v]) .

Act := function(M, v)
  return TransposedMat(M * TransposedMat([v]))[1];
end;
Print("# sigma u1 ", Act(Sigma9, Col(4)), " expect v1=e5\n");
Print("# sigma v1 ", Act(Sigma9, Col(5)), " expect u1+v1\n");

# Define X by images of basis and complete to a matrix.
X9 := IdentityMat(9, F2);
# shear copy 1 into f1: u1 |-> u1+f1, v1 |-> v1+f1
X9[1][4] := O2; X9[1][5] := O2;
Print("# X9 ord ", OrdMat(X9), " commutes T? ", X9 * T9 = T9 * X9, "\n");
Y9 := Sigma9 * X9 * Sigma9^-1;
Z9 := Sigma9 * Y9 * Sigma9^-1;
Print("# Y=X? ", Y9 = X9, " XY=YX ", X9 * Y9 = Y9 * X9, " sigma Y = XY ", Sigma9 * Y9 * Sigma9^-1 = X9 * Y9, "\n");
Print("# ords ", OrdMat(X9), OrdMat(Y9), OrdMat(X9 * Y9), "\n");
