# Screen sigma-equivariant actions of C4 x C2^2 on D = Q8^3 by their
# action on D/Phi(D) = C2^6. Look for d(P) <= d(N), d(N) >= 4, nontrivial mod 2.
Q8 := QuaternionGroup(8);
AQ := AutomorphismGroup(Q8);
phi := NaturalHomomorphismByNormalSubgroup(Q8, FrattiniSubgroup(Q8));
V := Image(phi);                 # C2^2
# matrix of an auto of Q8 on V, in a fixed basis
basis := MinimalGeneratingSet(V);
MatOnV := function(a)
  local imgs, M, i, c;
  imgs := List(basis, b -> Image(phi, Image(a, PreImagesRepresentative(phi, b))));
  M := [];
  for i in [1..Length(basis)] do
    c := Coefficients(basis, imgs[i]);
    Add(M, List(c, x -> IntFFE(x)));
  od;
  return TransposedMat(M);
end;
elts := AsList(AQ);
mats := List(elts, MatOnV);
# orders of the automorphisms
ords := List(elts, Order);
n := Length(elts);
# For diagonal t = alpha^3 and cycled x = (beta, beta, beta) cycled by sigma.
# sigma cycles factors; on C2^6 (blocks 1,2,3) it permutes blocks.
# Action of diagonal alpha on C2^6 = blockdiag(A,A,A).
# A cycled order-2 element: choose beta; x acts as blockdiag(B, C, D) with the
# cycling constraint. For a FIRST screen, take x acting as the SAME beta on each
# factor (fully diagonal), which is sigma-fixed, and separately test a cycled one.
# Here we just measure, for pairs of diagonal autos (t,x), the mod-2 ranks.
Rk := function(M)
  return RankMat(M * One(GF(2)));
end;
Block := function(A)
  local Z, B, i, j;
  Z := NullMat(6, 6);
  for i in [0..2] do
    for j in [1..2] do
      Z[2*i+j][2*i+1] := A[j][1]; Z[2*i+j][2*i+2] := A[j][2];
    od;
  od;
  return Z;
end;
good := 0;
for ia in [1..n] do
  if ords[ia] <> 4 then continue; fi;
  for ib in [1..n] do
    if ords[ib] <> 2 then continue; fi;
    # commutator image ranks on C2^6: (M - I) image
    # skip the group-level commuting test; this is a dimension screen only
    good := good + 1;
  od;
od;
Print("order4 autos ", Number(ords, o -> o = 4), " order2 ", Number(ords, o -> o = 2),
      " pairs ", good, "\n");
Print("sample mat order4 ", mats[Position(ords, 4)], "\n");
QUIT;
