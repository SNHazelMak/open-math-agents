SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Referee test of H2.3/H2.4: if l = Omega1Z(P) cap C(P) has order 2 (C = id, derived, gamma3),
# then any two isomorphic normal subgroups X,Y with C(X)<>1 satisfy X/l ~ Y/l.
B1:=X->Omega(Centre(X),2,1);;
RuleList:=[["id",X->X],["der",DerivedSubgroup],["g3",X->CommutatorSubgroup(DerivedSubgroup(X),X)]];;
TestA:=function(n,ids,cpu)
 local st,start,i,P,R,NS,cls,c,X,Y,k,l,rule,C,id,a,b,q;
 st:=[0,0,0,0,0,0];start:=Runtime();
 for i in ids do
  if Runtime()-start>cpu then break;fi;
  P:=SmallGroup(n,i);st[1]:=st[1]+1;
  if IsAbelian(P) then continue;fi;
  R:=B1(P);
  rule:=Filtered(RuleList,r->Size(Intersection(R,r[2](P)))=2);
  if rule=[] then continue;fi;
  st[2]:=st[2]+1;
  NS:=Filtered(NormalSubgroups(P),X->Size(X)>1 and Size(X)<n);
  cls:=[];
  for X in NS do
   id:=IdGroup(X);
   k:=PositionProperty(cls,c->c[1]=id);
   if k=fail then Add(cls,[id,[X]]);else Add(cls[k][2],X);fi;
  od;
  for c in cls do
   if Length(c[2])<2 then continue;fi;
   for q in Combinations(c[2],2) do
    for a in rule do
     C:=a[2](q[1]);
     if IsTrivial(C) then continue;fi;
     l:=Intersection(R,a[2](P));
     Assert(0,IsSubset(C,l) and IsSubset(a[2](q[2]),l));
     st[3]:=st[3]+1;
     if IdGroup(q[1]/l)<>IdGroup(q[2]/l) then
      st[4]:=st[4]+1;Print("FAIL n=",n," i=",i," rule ",a[1]," X ",c[1],"\n");
     fi;
     if a[1]="id" then st[5]:=st[5]+1;fi;
     if a[1]<>"id" and Size(R)>2 then st[6]:=st[6]+1;fi;
    od;
   od;
  od;
 od;
 Print("n=",n," visited,eligibleP,pairTests,FAILS,cyclicCentreTests,higherRankRTests ",st," lastid ",i," cpu-ms ",Runtime()-start,"\n");
end;;
TestA(16,[1..14],10000);
TestA(32,[1..51],20000);
TestA(64,[1..267],60000);
TestA(128,[1..2328],330000);
TestA(256,List([0..2000],j->1+((j*26759) mod 56092)),280000);
QUIT;
