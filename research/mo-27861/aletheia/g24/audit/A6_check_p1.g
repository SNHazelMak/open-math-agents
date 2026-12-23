SetPrintFormattingStatus("*stdout*",false);
LoadPackage("autpgrp");

CheckPropagation := function(P)
  local A, Z, F, q, za, gens, passed, g, w;
  Z := Centre(P);
  if not IsElementaryAbelian(Z) then return 0; fi;
  A := AutomorphismGroup(P);
  if not IsPGroup(A) then return 0; fi;
  if PrimePGroup(A) <> SmallestPrimeDivisor(Size(P)) then
    Error("A is the wrong p-group");
  fi;
  passed := 1;
  if Exponent(Centre(A)) > SmallestPrimeDivisor(Size(P)) then
    Error("non-elementary centre of A");
  fi;
  F := FrattiniSubgroup(P);
  q := NaturalHomomorphismByNormalSubgroup(P,F);
  gens := GeneratorsOfGroup(P);
  for za in Elements(Centre(A)) do
    for g in gens do
      if Image(q,Image(za,g)) <> Image(q,g) then
        Error("central automorphism not trivial on Frattini quotient");
      fi;
    od;
    for w in Elements(Z) do
      if Image(za,w) <> w then
        Error("central automorphism not trivial on centre");
      fi;
    od;
  od;
  return passed;
end;

tested := 0;
eligible := 0;
for n in [8,16,32,64,81,128,243] do
  for i in [1..NrSmallGroups(n)] do
    P := SmallGroup(n,i);
    if IsElementaryAbelian(Centre(P)) then
      A := AutomorphismGroup(P);
      if IsPGroup(A) and PrimePGroup(A) = SmallestPrimeDivisor(n) then
        eligible := eligible + 1;
        tested := tested + CheckPropagation(P);
      fi;
    fi;
  od;
  Print("ORDER ",n," eligible=",eligible," tested=",tested,"\n");
od;
Print("A6_PROPAGATION_PASS ",tested," ",eligible,"\nDONE\n");
