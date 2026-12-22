# C2 x (PSL(2,8):C9). Plain tower 9072 -> 4536 -> 9072; Hom(C2,Z)=2 restores the lost factor under F_2.
FA := [2];
P := PGammaL(2, 8);
S := DerivedSubgroup(P);
f := First(AsList(P), x -> not x in S and Order(x) = 3);
D := DirectProduct(P, CyclicGroup(IsPermGroup, 9), CyclicGroup(IsPermGroup, 2));
e1 := Embedding(D, 1);
e2 := Embedding(D, 2);
CAND := Group(Concatenation(List(GeneratorsOfGroup(S), x -> Image(e1, x)),
  [Image(e1, f) * MinimalGeneratingSet(Image(e2))[1]],
  List(GeneratorsOfGroup(Image(Embedding(D, 3))), x -> x)));
