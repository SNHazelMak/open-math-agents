# C2 x C2^3:(C7:C81). Same drop 9072 -> 4536, cancelled by Hom(C2, C2 x C27).
FA := [2];
L := Elements(GF(8));
t := PermList(List(L, x -> Position(L, x + One(GF(8)))));
m := PermList(List(L, x -> Position(L, x * Z(8))));
f := PermList(List(L, x -> Position(L, x ^ 2)));
z := PermList(Concatenation([1 .. 8], List([1 .. 81], i -> 8 + (i mod 81) + 1)));
H := Group(t, m, f * z);
CAND := DirectProduct(H, CyclicGroup(IsPermGroup, 2));
