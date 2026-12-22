# Mixed central product of SmallGroup(64,41) and SmallGroup(32,6), identifying their
# unique central involutions. Both factors are nonabelian, the product is not direct,
# and a C4 quotient meets both factors. Measured Case-2 score about 81.8.
Candidate := function()
  local g8A, g8B, g8D, g8e1, g8e2, g8za, g8zb, g8q;
  g8A := SmallGroup(64, 41);
  g8B := SmallGroup(32, 6);
  g8D := DirectProduct(g8A, g8B);
  g8e1 := Embedding(g8D, 1);
  g8e2 := Embedding(g8D, 2);
  g8za := First(Centre(g8A), z -> Order(z) = 2);
  g8zb := First(Centre(g8B), z -> Order(z) = 2);
  g8q := NaturalHomomorphismByNormalSubgroup(g8D,
            Subgroup(g8D, [Image(g8e1, g8za) * Image(g8e2, g8zb)^-1]));
  return Image(IsomorphismPcGroup(Image(g8q)));
end;
