# g3_B3 variant: blocks [4,4]. Island B1 (g2 copy of parent, 74.29): P = C2^8 : C4, where the generator of C4 acts on C2^8 by J4 + J4 (two Jordan blocks of size 4).
# d(P) = 3, |P| = 1024, and the C4-kernel N is not Phi(P) (Phi(P) = [A,c] A^2 has index 8 in P).
Candidate := function()
  local blocks, n, J, X, gens, G, i, T, M, Q, b, off, k;
  blocks := [4, 4];
  n := Sum(blocks) + 1;
  J := IdentityMat(n, GF(2));
  off := 0;
  for b in blocks do
    for k in [1 .. b - 1] do
      J[off + k][off + k + 1] := One(GF(2));
    od;
    off := off + b;
  od;
  X := J;
  gens := [X];
  for i in [1 .. n - 1] do
    T := IdentityMat(n, GF(2));
    T[i][n] := One(GF(2));
    Add(gens, T);
  od;
  G := Group(gens);
  Q := Image(IsomorphismPcGroup(G));
  return Q;
end;


