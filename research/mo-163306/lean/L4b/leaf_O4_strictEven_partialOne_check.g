SizeScreen([4000,24]);
LoadPackage("smallgrp");
# S1 (pairing lemma 2.2): B<>C abelian normal self-centralizing in P, I=B meet C, [B,P]<=I.
#    Then for every x in P: [C,x]<=I  <=>  x centralizes [B,C].
# S2 (centre lemma 3.2): N normal, P/N ~ C2^2, B abelian normal self-centralizing, BN=P, [B,P]<=B meet N.
#    Then [B,Z(N)] <= Z(P).
s1:=0; f1:=0; s2:=0; f2:=0;
for n in [32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
    if n=128 and i mod 5<>0 then continue; fi;
    P:=SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    ab:=Filtered(NormalSubgroups(P),x->IsAbelian(x) and Centralizer(P,x)=x);
    for B in ab do
      for C in ab do
        if B=C then continue; fi;
        I:=Intersection(B,C);
        if not IsSubset(I,CommutatorSubgroup(B,P)) then continue; fi;
        s1:=s1+1;
        BC:=CommutatorSubgroup(B,C);
        for x in List(ConjugacyClasses(P),Representative) do
          if IsSubset(I,CommutatorSubgroup(C,Subgroup(P,[x]))) <> IsSubset(Centralizer(P,x),BC) then
            f1:=f1+1; Print("FAIL S1 ",[n,i],"\n");
          fi;
        od;
      od;
      for N in Filtered(NormalSubgroups(P),x->Index(P,x)=4) do
        if not IsElementaryAbelian(P/N) then continue; fi;
        if Size(ClosureGroup(B,N))<>Size(P) then continue; fi;
        if not IsSubset(Intersection(B,N),CommutatorSubgroup(B,P)) then continue; fi;
        s2:=s2+1;
        if not IsSubset(Centre(P),CommutatorSubgroup(B,Centre(N))) then
          f2:=f2+1; Print("FAIL S2 ",[n,i],"\n");
        fi;
      od;
    od;
  od;
  Print("order ",n," S1 tests ",s1," fails ",f1," S2 tests ",s2," fails ",f2,"\n");
od;
QUIT;
