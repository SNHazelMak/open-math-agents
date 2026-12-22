LoadPackage("autpgrp");

P := function(m)
  local A,a,b,q,theta,C,act;
  A := AbelianGroup([2^m,2]);
  a := A.1;
  b := A.2;
  q := 2^(m-2);
  theta := GroupHomomorphismByImages(
    A,A,[a,b],[a^(q+1)*b,a^(2*q)*b]);
  C := CyclicGroup(IsPcGroup,2);
  act := GroupHomomorphismByImages(C,Group(theta),[C.1],[theta]);
  return SemidirectProduct(C,act,A);
end;

for m in [4..8] do
  G := P(m);
  R := AutomorphismGroupPGroup(G);
  Print("m=",m,
        " expected=",2^(m+2),
        " invariants=", [Size(G),RankPGroup(G),
          NilpotencyClassOfGroup(G),AbelianInvariants(Centre(G)),
          R.size],
        " fixed=",IsomorphismGroups(R.group,G)<>fail,"\n");
od;
Print("DONE\n");
QUIT;
