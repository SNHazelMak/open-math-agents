# (C27 x PSL(2,8)) rtimes C3. Same diagonal field/order-3 action as the C9
# case, but the fixed subgroup of the order-3 auto on C27 is C9, so the stem
# centre is larger and may survive a second automorphism step.
BuildP := function(k)
  local C, S, N, eC, eS, AC, a3, AS, inners, f, gens, af;
  C := CyclicGroup(3^k);
  S := PSL(2, 8);
  N := DirectProduct(C, S);
  eC := Embedding(N, 1);
  eS := Embedding(N, 2);
  AC := AutomorphismGroup(C);
  a3 := First(AsList(AC), a -> Order(a) = 3);
  AS := AutomorphismGroup(S);
  inners := InnerAutomorphismsAutomorphismGroup(AS);
  f := First(AsList(AS), x -> Order(x) = 3 and not x in inners);
  gens := Concatenation(List(GeneratorsOfGroup(C), x -> Image(eC, x)),
                        List(GeneratorsOfGroup(S), x -> Image(eS, x)));
  af := GroupHomomorphismByImages(N, N, gens,
    Concatenation(List(GeneratorsOfGroup(C), x -> Image(eC, Image(a3, x))),
                  List(GeneratorsOfGroup(S), x -> Image(eS, Image(f, x)))));
  return SemidirectProduct(Group(af), N);
end;
CAND := BuildP(3);
