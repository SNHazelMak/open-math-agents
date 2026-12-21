# GAP candidate: a nonsplit C8 extension of the parent semidirect product.
Candidate := function()
  local blocks, n, J, gens, G, i, T, b, k, off, X, Q;
  blocks := [4, 2, 2, 1];
  n := Sum(blocks) + 1;
  J := IdentityMat(n, GF(2));
  off := 0;
  for b in blocks do
    for k in [1 .. b - 1] do
      J[off + k][off + k + 1] := One(GF(2));
    od;
    off := off + b;
  od;
  gens := [J];
  for i in [1 .. n - 1] do
    X := IdentityMat(n, GF(2));
    X[i][n] := One(GF(2));
    Add(gens, X);
  od;
  G := Group(gens);
  Q := Image(IsomorphismPcGroup(G));
  return Q;
end;
