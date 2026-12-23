# Dim-9 module: two order-4 Jordan blocks plus a fixed vector. Search C(t) for a C2^2.
SizeScreen([8000, 24]);
n := 9;;
z := Z(2)^0;; o := 0*Z(2);;
N4 := [[o,o,o,o],[z,o,o,o],[o,z,o,o],[o,o,z,o]];; # nilpotent block, columns are images? 
# Build t = I+N on two blocks of 4 and a fixed 1, as a GAP matrix acting on the left
# of column vectors. t*e_i = column i.
t := NullMat(n, n, GF(2));;
for i in [1..n] do t[i][i] := z; od;
# block 1: positions 1..4, N e2=e1, N e3=e2, N e4=e3 so t e2=e1+e2 etc.
t[1][2] := z; t[2][3] := z; t[3][4] := z;
# block 2: positions 5..8
t[5][6] := z; t[6][7] := z; t[7][8] := z;
t := t * One(GL(n, GF(2)));; # convert to GL element
Print("order t ", Order(t), "\n");
C := Centralizer(GL(n, GF(2)), t);
Print("|C| ", Size(C), "\n");
invs := Filtered(Elements(C), m -> Order(m) = 2);
Print("involutions ", Length(invs), "\n");

# commutator-space dimension of a linear map: rank of m+I
RankMoved := function(m)
  return RankMat(m + m^0);
end;
Print("t moves ", RankMoved(t), " t2 moves ", RankMoved(t^2), "\n");

best := [];;
for i in [1..Length(invs)] do
  for j in [i+1..Length(invs)] do
    x := invs[i]; y := invs[j];
    if not (x*y = y*x and Order(x*y) = 2) then continue; fi;
    if x*y = x or x*y = y then continue; fi;
    moved := RankMat((t+t^0)*One(GL(n,GF(2)))); # placeholder
    # joint image of (t-1), (x-1), (y-1)
    joint := RankMat(Concatenation(TransposedMat(t+t^0), TransposedMat(x+x^0), TransposedMat(y+y^0)));
    rec := [joint, RankMoved(x), RankMoved(y), i, j];
    if best = [] or joint > best[1] then best := rec; Print("better ", rec, "\n"); fi;
  od;
od;
Print("BEST ", best, "\n");
QUIT;
