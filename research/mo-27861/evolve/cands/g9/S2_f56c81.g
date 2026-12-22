# (C81 x C2^3) rtimes (C7:C3), the next 3-power of the coupled Frobenius
# group. Pre-scan: |G| = 13608, |Z| = 27, |Aut| = 27216, |Z(Aut)| = 27.
# The larger stem centre may still be present at the second automorphism step.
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
CAND := BuildF(4);
