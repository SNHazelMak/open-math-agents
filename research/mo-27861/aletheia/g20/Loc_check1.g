Read("../screenlib.g");;
ScreenSelfTest();
LocTower := function(P, p, label)
  local A, B, C, h, z, u;
  A := AutSucc(P);
  if Set(FactorsInt(Size(A)))<>[p] then Error("wrong first prime"); fi;
  z := AbelianInvariants(Centre(P));
  u := AbelianInvariants(P);
  B := AutomorphismGroup(A);
  h := Size(B);
  Print(label," orders ",Size(P)," ",Size(A)," ",h," Z ",z," U ",u,
        " ZA ",AbelianInvariants(Centre(A))," UA ",AbelianInvariants(A),
        " second_same_prime ",Set(FactorsInt(h))=[p],"\n");
end;;
for i in [31,41,50,53,90,92] do
  LocTower(SmallGroup(729,i),3,[729,i]);
od;
for i in [18,24,28,30,32,46,47,48,49,50,51,55,56,57,61,62,63,68,70,72,74,75,77,89,
          119,163,164,165,167,169,170,171,172,176,186,198,215,219,223,265,283,300,383] do
  LocTower(SmallGroup(2187,i),3,[2187,i]);
od;
Print("CHECK 1 END\n");
QUIT_GAP(0);
