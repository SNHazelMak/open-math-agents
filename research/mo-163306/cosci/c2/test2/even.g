SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
Third2:=X->CommutatorSubgroup(DerivedSubgroup(X),X);;
EvenSweep2:=function(n,ids,lim)
 local st,i,P,T,B,Z,K,xx,E,stt;
 stt:=Runtime();st:=List([1..7],j->0);
 for i in ids do
  if Runtime()-stt>lim then break;fi;
  P:=SmallGroup(n,i);st[1]:=st[1]+1;
  if IsAbelian(P) or Length(AbelianInvariants(P))>5 then continue;fi;
  T:=Omega(P,2,1);B:=Soc2(T);Z:=Centre(P);E:=Centralizer(P,B);
  if Size(E)*2=Size(P) then
   st[2]:=st[2]+1;
   Assert(0,IsSubset(E,T) and B=Soc2(E));
   if not IsTrivial(Third2(E)) then st[3]:=st[3]+1;fi;
  fi;
  if not IsSubset(Z,B) then continue;fi;
  st[4]:=st[4]+1;
  for K in MaximalSubgroupClassReps(P) do
   xx:=First(GeneratorsOfGroup(P),x->not x in K and ForAll(GeneratorsOfGroup(K),k->Comm(x,k) in Z));
   if xx=fail then continue;fi;
   st[5]:=st[5]+1;
   Assert(0,Third2(P)=Third2(K));
   if Order(xx)<=4 and ForAll(GeneratorsOfGroup(K),k->IsOne(Comm(xx,k)^2)) then
    Assert(0,Agemo(P,2,2)=Agemo(K,2,2));
   fi;
   if not IsTrivial(Third2(K)) then st[6]:=st[6]+1;fi;
   if not xx in Z then st[7]:=st[7]+1;fi;
   break;
  od;
 od;
 Print("order ",n," visited,intrinsicEven,evenThirdNontriv,centralB,extension,nontrivThird,noncentralLift ",st," cpu-ms ",Runtime()-stt,"\n");
end;;
for n2 in [16,32,64,128] do EvenSweep2(n2,[1..NumberSmallGroups(n2)],35000);od;
for n2 in [256,512] do EvenSweep2(n2,List([0..1000],j->1+((j*9973) mod NumberSmallGroups(n2))),30000);od;
