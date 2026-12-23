Read("Ltw3_ver1_lib.g");
# Section 4 edge checks: F_A(P x T) = F_A(P) x F_A(T); odd modules Hom(A,Z(T)) make F_A(T) even;
# S1 inversion strictness for abelian exponent > 2; F_A(C2) = C2^k.
Id := G -> IdGroup(G);;
for KI in KS{[1,3]} do
  K := KI[2]; inv := KI[3];
  for pr in [ [CyclicGroup(2),CyclicGroup(3)], [CyclicGroup(4),CyclicGroup(3)],
              [SmallGroup(8,3),CyclicGroup(3)], [CyclicGroup(2),CyclicGroup(9)],
              [CyclicGroup(2),SmallGroup(27,3)], [SmallGroup(8,4),CyclicGroup(5)] ] do
    P := pr[1]; T := pr[2];
    N := DirectProduct(P,T);
    if Size(N)*Size(K) > 1000 then continue; fi;
    YN := Succ(K,inv,N); YP := Succ(K,inv,P); YT := Succ(K,inv,T);
    ok := IdGroup(YN) = IdGroup(DirectProduct(YP,YT));
    Print(KI[1]," P=",Id(P)," T=",Id(T)," F(N)=",Id(YN)," F(P)=",Id(YP)," F(T)=",Id(YT),
          " split=",ok," |F(T)| odd=",IsOddInt(Size(YT)),
          " Hom(A,Z(T))=",HomOrder(inv,Centre(T)),"\n");
    if not ok then Print("FAIL split\n"); QUIT_GAP(1); fi;
    # odd module nontrivial => Aut(F(T)) even
    if HomOrder(inv,Centre(T))>1 and IsOddInt(Size(AutomorphismGroup(YT))) then
      Print("FAIL inversion of odd module\n"); QUIT_GAP(1); fi;
  od;
od;
# abelian exponent > 2: strict
for KI in KS{[1,2,3]} do
  for P in [CyclicGroup(4), CyclicGroup(8), AbelianGroup([2,4]), AbelianGroup([4,4])] do
    Y := Succ(KI[2],KI[3],P);
    if Rank2(Y) <= Rank2(P) then Print("FAIL inversion strict\n"); QUIT_GAP(1); fi;
  od;
  Y := Succ(KI[2],KI[3],CyclicGroup(2));
  Print(KI[1]," F(C2)=",IdGroup(Y),"\n");
od;
Y := Succ(KS[4][2],KS[4][3],CyclicGroup(2)); Print("C2xC2 F(C2)=",IdGroup(Y),"\n");
if IdGroup(Y) <> [4,2] then Print("FAIL F(C2)\n"); QUIT_GAP(1); fi;
Print("DONE OK\n");

