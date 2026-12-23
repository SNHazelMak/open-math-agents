# Split extension (Z/8)^3 rtimes (C4 x C2^2). T = I+2A acts trivially mod 2
# (order 4, image order 64); X,Y order 2 commute with T and kill exactly one
# coinvariant mod 2, so d(M) = d(N) = 4 and d(P) = 5, with |M'| = |N'| = 64.
Candidate := function()
  local N, g, auto, aT, aX, aY, A, P;
  N := AbelianGroup([8, 8, 8]);
  g := GeneratorsOfGroup(N);
  auto := function(M)
    return GroupHomomorphismByImages(N, N, g,
      List([1..3], i -> Product([1..3], j -> g[j] ^ M[j][i])));
  end;
  aT := auto([[3, 2, 0], [0, 3, 0], [0, 0, 3]]);
  aX := auto([[3, 0, 0], [0, 7, 0], [0, 1, 1]]);
  aY := auto([[3, 0, 0], [0, 3, 0], [0, 1, 5]]);
  A := Group([aT, aX, aY]);
  P := SemidirectProduct(A, N);
  return Image(IsomorphismPcGroup(P));
end;
