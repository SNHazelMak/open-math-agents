Read("../../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;
cnt:=0;; bad:=0;;
for n in [16,32,64,128] do
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if not IsAbelian(P) and NilpotencyClassOfGroup(P)=2 and IsCyclic(Centre(P)) then
      A:=AutomorphismGroup(P);
      if IsPGroup(A) then
        Y:=AutSucc(P); cExp:=Exponent(Centre(P));
        ez:=Exponent(Centre(Y)); ea:=Exponent(Y/DerivedSubgroup(Y));
        cnt:=cnt+1;
        Print("C2CC ",[n,i]," E=",cExp," expZ(A)=",ez," exp(A/A')=",ea,"\n");
        if cExp>=4 and Minimum(ez,ea)>=cExp then bad:=bad+1; Print("L2P-FAIL ",[n,i],"\n"); fi;
        if cExp=2 and IdGroup(P)<>[8,3] then bad:=bad+1; Print("L2P-FAIL-E2 ",[n,i],"\n"); fi;
      fi;
    fi;
  od;
od;
Print("L2P-CHECK count=",cnt," bad=",bad,"\n");
ScreenPass();


