M3_spsl := function(k)
  local P, S, f, D, e1, e2, H;
  P := PGammaL(2,8);
  S := DerivedSubgroup(P);
  f := First(AsList(P), x -> not x in S and Order(x) = 3);
  D := DirectProduct(P, CyclicGroup(IsPermGroup, 3^k), CyclicGroup(IsPermGroup, 2));
  e1 := Embedding(D, 1); e2 := Embedding(D, 2);
  H := Group(Concatenation(List(GeneratorsOfGroup(S), x -> Image(e1, x)),
        [Image(e1, f) * MinimalGeneratingSet(Image(e2))[1] ],
        List(GeneratorsOfGroup(Image(Embedding(D, 3))), x -> x)));
  return H;
end;
CAND := M3_spsl(3);
