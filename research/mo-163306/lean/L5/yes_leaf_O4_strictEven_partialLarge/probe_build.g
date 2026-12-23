N := AbelianGroup([8, 8, 8]);
g := GeneratorsOfGroup(N);
auto := function(M)
  return GroupHomomorphismByImages(N, N, g,
    List([1..3], i -> Product([1..3], j -> g[j] ^ M[j][i])));
end;
aT := auto([[1,2,0],[0,1,2],[2,0,1]]);
aX := auto([[1,0,0],[0,1,4],[4,0,1]]);
aY := auto([[1,4,0],[0,1,0],[4,0,1]]);
Print("bijective ", IsBijective(aT), " ", IsBijective(aX), " ", IsBijective(aY), "\n");
Print("orders ", Order(aT), " ", Order(aX), " ", Order(aY), "\n");
A := Group([aT, aX, aY]);
Print("complement order ", Size(A), "\n");
P := SemidirectProduct(A, N);
Print("P order ", Size(P), " id ", IsPcGroup(P), "\n");
Pc := Image(IsomorphismPcGroup(P));
Print("d ", Length(AbelianInvariants(Pc)), " class ", NilpotencyClassOfGroup(Pc),
      " exp ", Exponent(Pc), " derived ", Size(DerivedSubgroup(Pc)), "\n");
QUIT;
