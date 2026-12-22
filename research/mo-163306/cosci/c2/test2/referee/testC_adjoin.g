SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
B1:=X->Omega(Centre(X),2,1);;
st:=[0,0,0,0,0];;
for n in [32,64,128] do
 start:=Runtime();
 for i in [1..NumberSmallGroups(n)] do
  if Runtime()-start>150000 then break;fi;
  G:=SmallGroup(n,i); if IsAbelian(G) then continue;fi; st[1]:=st[1]+1;
  for K in MaximalSubgroups(G) do
   for s in Filtered(AsList(G),x->not x in K){[1..Minimum(6,n/2)]} do
    if ForAll(GeneratorsOfGroup(K),k->Comm(s,k) in Centre(G)) then
     st[2]:=st[2]+1;
     if CommutatorSubgroup(DerivedSubgroup(G),G)<>CommutatorSubgroup(DerivedSubgroup(K),K) then st[3]:=st[3]+1;Print("FAIL g3 ",[n,i],"\n");fi;
     if IsOne(s^2) and ForAll(GeneratorsOfGroup(K),k->IsOne(Comm(s,k)^2)) then
      st[4]:=st[4]+1;
      if Agemo(G,2,2)<>Agemo(K,2,2) then st[5]:=st[5]+1;Print("FAIL agemo ",[n,i],"\n");fi;
     fi;
    fi;
   od;
  od;
 od;
 Print("n=",n," groups,adjoinTests,g3FAIL,agemoTests,agemoFAIL ",st,"\n");
od;
P:=SmallGroup(128,696);; R:=B1(P);;
X:=Filtered(NormalSubgroups(P),x->Size(x)=32 and IdGroup(x)=[32,22]);;
Print("SG(128,696): |R|=",Size(R)," #normal SG(32,22)=",Length(X)," quotient ids by R ",List(X,x->IdGroup(x/R)),"\n");
QUIT;
