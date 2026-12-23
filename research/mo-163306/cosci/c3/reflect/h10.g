SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
P := SmallGroup(128,696);; FrP := FrattiniSubgroup(P);; NS := NormalSubgroups(P);;
Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,FrP));; Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));;
for N in Ns do for M in Ms do
  if Size(ClosureGroup(M,N)) = Size(P) and IdGroup(M) = IdGroup(N) then
    tP := CharacterTable(P);; tN := CharacterTable(N);; tM := CharacterTable(M);;
    resN := List(Irr(tP), c -> RestrictedClassFunction(c, tN));;
    matN := List(resN, r -> List(Irr(tN), x -> ScalarProduct(tN, r, x)));;
    resM := List(Irr(tP), c -> RestrictedClassFunction(c, tM));;
    matM := List(resM, r -> List(Irr(tM), x -> ScalarProduct(tM, r, x)));;
    Print("|Irr(P)|=", Length(Irr(tP)), " |Irr(N)|=", Length(Irr(tN)), " |Irr(M)|=", Length(Irr(tM)),
          " rank matN=", RankMat(matN), " rank matM=", RankMat(matM), "\n");
    QUIT;
  fi;
od; od;
QUIT;
