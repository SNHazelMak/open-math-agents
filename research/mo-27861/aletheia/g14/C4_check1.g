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

for m in [7,8] do
  G := P(m);
  R1 := AutomorphismGroupPGroup(G);
  A1 := R1.group;
  R2 := AutomorphismGroupPGroup(A1);
  Print("m=",m,
        " |P|=",Size(G),
        " rank=",RankPGroup(G),
        " class=",NilpotencyClassOfGroup(G),
        " Z=",AbelianInvariants(Centre(G)),
        " |AutP|=",R1.size,
        " AutP2group=",IsPGroup(A1),
        " AutPisoP=",IsomorphismGroups(A1,G)<>fail,
        " |Aut2P|=",R2.size,
        " Aut2PisoP=",IsomorphismGroups(R2.group,G)<>fail,"\n");
od;
Print("DONE\n");
QUIT;
