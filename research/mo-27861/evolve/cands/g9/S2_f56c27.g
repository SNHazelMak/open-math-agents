# (C27 x C2^3) rtimes (C7:C3). C3 acts by the order-3 auto on C27 and by
# Frobenius on GF(8); C7 multiplies GF(8). Solvable analogue of the PSL
# coupling: |G| = 4536, |Z| = 9 stem, and a pre-scan gave |Aut| = 2|G|
# with the same centre order.
BuildF := function(k)
  local C, V, N, eC, eV, AC, a3, AV, S, N7, t, f, gens, af, at, H;
  C := CyclicGroup(3^k);
  V := ElementaryAbelianGroup(8);
  N := DirectProduct(C, V);
  eC := Embedding(N, 1);
  eV := Embedding(N, 2);
  AC := AutomorphismGroup(C);
  a3 := First(AsList(AC), a -> Order(a) = 3);
  AV := AutomorphismGroup(V);
  S := SylowSubgroup(AV, 7);
  N7 := Normalizer(AV, S);
  t := First(AsList(S), x -> Order(x) = 7);
  f := First(AsList(N7), x -> Order(x) = 3);
  gens := Concatenation(List(GeneratorsOfGroup(C), x -> Image(eC, x)),
                        List(GeneratorsOfGroup(V), x -> Image(eV, x)));
  af := GroupHomomorphismByImages(N, N, gens,
    Concatenation(List(GeneratorsOfGroup(C), x -> Image(eC, Image(a3, x))),
                  List(GeneratorsOfGroup(V), x -> Image(eV, Image(f, x)))));
  at := GroupHomomorphismByImages(N, N, gens,
    Concatenation(List(GeneratorsOfGroup(C), x -> Image(eC, x)),
                  List(GeneratorsOfGroup(V), x -> Image(eV, Image(t, x)))));
  H := Subgroup(AutomorphismGroup(N), [af, at]);
  return SemidirectProduct(H, N);
end;
CAND := BuildF(3);
