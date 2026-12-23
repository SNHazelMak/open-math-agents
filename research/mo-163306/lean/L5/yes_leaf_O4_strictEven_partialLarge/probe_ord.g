SizeScreen([4000, 24]);;
OrdMat := function(M)
  local A, k, I;
  I := IdentityMat(Length(M), M[1][1]);
  A := M; k := 1;
  while A <> I and k < 64 do A := A * M; k := k + 1; od;
  if A <> I then return 0; fi;
  return k;
end;
CountOrd := function(modulus, label)
  local R, S, I, a, b, c, M, n4, n8, n2, o;
  R := Integers mod modulus;
  I := IdentityMat(3, One(R));
  S := [[0, 0, 1], [1, 0, 0], [0, 1, 0]] * One(R);
  n4 := 0; n8 := 0; n2 := 0;
  for a in R do for b in R do for c in R do
    M := a * I + b * S + c * S^2;
    o := OrdMat(M);
    if o = 4 then n4 := n4 + 1; fi;
    if o = 8 then n8 := n8 + 1; fi;
    if o = 2 then n2 := n2 + 1; fi;
  od; od; od;
  Print(label, " commutant units-ish ord2=", n2, " ord4=", n4, " ord8=", n8, "\n");
end;
CountOrd(4, "Z/4");
CountOrd(8, "Z/8");
CountOrd(16, "Z/16");

# GL(3,2) element orders
elts := Elements(GL(3, 2));
Print("GL32 orders ", Collected(List(elts, OrdMat)), "\n");

# Is there an order-4 matrix in M_3(Z/8) at all that is a polynomial in S? already counted.
# Search a larger commutant: two copies of the permutation module (Z/4)^3 + (Z/4)^3,
# T = diag(poly, poly) still order dividing 2 if each is. Off-diagonal blocks in the commutant
# of sigma acting the same way on both copies: matrices over the group algebra.
# Group algebra R[C3] has units of 2-power order?
# For R=Z/4, R[C3] ~= R[x]/(x^3-1). Units enumerated by the 4^3=64 polynomials; we just saw ord4=0.
# So a single copy has no order-4 sigma-linear auto. Multiple copies: M_m(R[C3]).
# For m=2, an element [[a,b],[c,d]] with a,b,c,d in the 64-element algebra.
# 64^4 = 2^24 too many. Sample unipotent I+2N and I+S-block.
Print("start block search\n");
R := Integers mod 4;
Z := Zero(R); O := One(R);
S3 := [[Z, Z, O], [O, Z, Z], [Z, O, Z]];
I3 := IdentityMat(3, R);
# 6x6 matrices: two copies. T = block [[I, N],[0, I]] with N a poly, or [[P, 0],[0, P]].
# (block unipotent)^2 = I + off-diagonal squared. If N has entries in 2R, order may be 2.
nHit := 0;
polys := [];
for a in R do for b in R do for c in R do
  Add(polys, a * I3 + b * S3 + c * S3^2);
od; od; od;
for P in polys do
  for N in polys do
    # T = [[P, N],[0, P]]
    T := NullMat(6, 6, R);
    T{[1..3]}{[1..3]} := P;
    T{[4..6]}{[4..6]} := P;
    T{[1..3]}{[4..6]} := N;
    o := OrdMat(T);
    if o = 4 then nHit := nHit + 1; fi;
  od;
od;
Print("upper-triangular block ord4 hits ", nHit, " out of ", Length(polys)^2, "\n");
