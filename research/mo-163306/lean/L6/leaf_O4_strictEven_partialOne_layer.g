SizeScreen([4000,24]);
# Screen for the linear-algebra core of Lemma Y / Prop G (cyclic case):
# for a unipotent h on F2^m: (i) order(h)=2^t with 2^(t-1) < D(h) <= 2^t;
# (ii) D(h^(2u)) = ceil(D(h)/2) for odd u;
# (iii) the inequality D(h) <= D(h^(2u))+1 forces h^4 = 1.
Dnil := function(h) local X, k, Y; X := h - One(h); Y := One(h); k := 0;
  while not IsZero(Y) do Y := Y*X; k := k+1; od; return k; end;
fails := 0; tests := 0;
for m in [2..9] do
  U := Group(List([1..m-1], function(i) local M; M := IdentityMat(m,GF(2)); M[i][i+1] := One(GF(2)); return M; end));
  for rep in [1..400] do
    h := Product(List([1..m], j -> PseudoRandom(U)));
    # conjugate into a random basis
    g := PseudoRandom(GL(m,2)); h := g^-1*h*g;
    D := Dnil(h); o := Order(h); tests := tests+1;
    if not (o = 2^LogInt(o,2) and (o=1 or (o/2 < D and D <= o))) then fails := fails+1; fi;
    for u in [1,3,5,7] do
      if D > 0 and Dnil(h^(2*u)) <> QuoInt(D+1,2) then fails := fails+1; fi;
    od;
    if D <= Dnil(h^2)+1 and not IsOne(h^4) then fails := fails+1; fi;
  od;
od;
Print("tests ", tests, " fails ", fails, "\n");
QUIT;

