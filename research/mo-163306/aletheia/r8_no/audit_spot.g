SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
bad:=[];;
CheckColl:=function(P)
 local x,y,c,r,lhs,rhs,e,k,X,C,w;
 X:=DerivedSubgroup(P); C:=CommutatorSubgroup(X,P);
 if NilpotencyClassOfGroup(P)>3 then return; fi;
 for x in GeneratorsOfGroup(P) do
  for y in GeneratorsOfGroup(P) do
   c:=Comm(y,x);
   for r in [2,4,8] do
    lhs:=(x*y)^r;
    rhs:=x^r*y^r*c^Binomial(r,2)*Comm(c,x)^Binomial(r,3)
         *Comm(c,y)^(Binomial(r,2)+2*Binomial(r,3));
    if lhs<>rhs then Add(bad,["coll",Size(P),r]); return; fi;
   od;
  od;
 od;
 e:=Maximum(2,Exponent(X),2*Exponent(C)); k:=e/2;
 if not IsSubgroup(Centre(P),C) then Add(bad,["CnotZ",Size(P)]); return; fi;
 for x in SmallGeneratingSet(X) do
  if not x^k in Centre(P) then Add(bad,["Xk",Size(P),e]); return; fi;
 od;
end;;
nchk:=0;;
for n in [16,32,64] do
 for i in [1..NrSmallGroups(n)] do
  P:=SmallGroup(n,i);
  if NilpotencyClassOfGroup(P)<=3 then CheckColl(P); nchk:=nchk+1; fi;
 od;
od;;
Print("class<=3 groups checked ",nchk," coll/Xk fails ",bad,"\n");;
idxfail:=[];; nidx:=0;;
for n in [16,32,64] do
 lim:=NrSmallGroups(n);
 if n=64 then lim:=80; fi;
 for i in [1..lim] do
  P:=SmallGroup(n,i);
  for D in NormalSubgroups(P) do
   if Index(P,D)>8 or Index(P,D)<4 then continue; fi;
   for M in IntermediateSubgroups(P,D).subgroups do
    if Index(M,D)<>4 or not IsElementaryAbelian(M/D) then continue; fi;
    nidx:=nidx+1;
    if Index(DerivedSubgroup(M),CommutatorSubgroup(D,M))>2 then
     Add(idxfail,[n,i]);
    fi;
   od;
  od;
 od;
od;;
Print("MD pairs ",nidx," index>2 ",idxfail,"\n");;
cyc:=0; noncyc:=0;;
for i in [1..NrSmallGroups(32)] do
 P:=SmallGroup(32,i);
 if RankPGroup(P)>2 then continue; fi;
 if NilpotencyClassOfGroup(P)<=2 then
  cyc:=cyc+1;
  if not IsCyclic(DerivedSubgroup(P)) then Add(bad,["cl2der",i]); fi;
 else
  if not IsCyclic(DerivedSubgroup(P)) then noncyc:=noncyc+1; fi;
 fi;
od;;
Print("order32 d<=2 class<=2 ",cyc," class>2 noncyclic derived ",noncyc,"\n");;
sep:=0;;
for i in [1..NrSmallGroups(64)] do
 P:=SmallGroup(64,i);
 if not IsSubgroup(Agemo(P,2,1),DerivedSubgroup(P)) then sep:=sep+1; fi;
od;;
Print("order64 derived not in squares ",sep,"\n");;
Print("audit_spot done fails ",bad,"\n");;
QUIT;
