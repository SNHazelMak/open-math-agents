# Same C2 x C2^3:(C7:C27), but A=C3 feeds the decaying 3-centre back: |F_3| = 3/2 |G|.
FA := [3];
L := Elements(GF(8));
t := PermList(List(L, x -> Position(L, x + One(GF(8)))));
m := PermList(List(L, x -> Position(L, x * Z(8))));
f := PermList(List(L, x -> Position(L, x ^ 2)));
z := PermList(Concatenation([1 .. 8], List([1 .. 27], i -> 8 + (i mod 27) + 1)));
H := Group(t, m, f * z);
CAND := DirectProduct(H, CyclicGroup(IsPermGroup, 2));
