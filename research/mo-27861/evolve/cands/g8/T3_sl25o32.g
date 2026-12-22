# Central product SL(2,5) o C32: |Aut|=|G|=1920, Z=C32 cyclic, so F_2 has order 2|G| and abelianisation stays cyclic.
FA := [2];
G := Image(IsomorphismPermGroup(SL(2, 5)));
C := CyclicGroup(IsPermGroup, 32);
D := DirectProduct(G, C);
e1 := Embedding(D, 1);
e2 := Embedding(D, 2);
zg := First(AsList(Centre(G)), x -> Order(x) = 2);
zc := First(AsList(Centre(C)), x -> Order(x) = 2);
N := Subgroup(D, [Image(e1, zg) * Image(e2, zc) ^ -1]);
CAND := D / N;
