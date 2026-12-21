# g3_B3: island B1 family, C4 acts on C2^8 by Jordan blocks (3,3,2) (parent used (4,2,2)); scored 74.29, no gain.
# d(P) = 3, |P| = 1024, and the C4-kernel N is not Phi(P) (Phi(P) = [A,c] A^2 has index 8 in P).
Candidate := function()
  local blocks, n, J, X, gens, G, i, T, M, Q, b, off, k;
  blocks := [3, 3, 2];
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


