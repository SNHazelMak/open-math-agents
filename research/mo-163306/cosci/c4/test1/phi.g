SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
PhiScreen4:=function(P,st)
 local R,ms,tt,M,N,A,B,T,U,W,tr,j,Z,Q,h,f,w,G;
 R:=Soc2(P);Q:=FrattiniSubgroup(P);
 ms:=Filtered(EvKernelsToC4(P),m->IsSubset(m,R));
 if IsEmpty(ms) then return;fi;
 tt:=EvTriples(P);
 for tr in tt[2] do
  N:=tr[1];if not IsSubset(N,R) then continue;fi;
  B:=FrattiniSubgroup(N);W:=Soc2(N);
  for M in ms do
   if ClosureGroup(M,N)<>P then continue;fi;
   A:=FrattiniSubgroup(M);if Size(A)<>Size(B) then continue;fi;
   T:=Intersection(A,B);st[1]:=st[1]+1;
   Assert(0,2*Index(Intersection(B,R),Intersection(T,R))<=Index(A,T));
   U:=Soc2(M);if Size(Intersection(A,U))<>Size(Intersection(B,W)) then continue;fi;
   st[2]:=st[2]+1;
   if Intersection(B,W)=Intersection(B,R) then
    st[3]:=st[3]+1;Assert(0,ClosureGroup(Intersection(A,R),B)<>ClosureGroup(A,B));
   fi;
   if not IsSubset(M,W) or Index(W,R)<>2 then continue;fi;
   st[4]:=st[4]+1;
   Z:=CommutatorSubgroup(W,M);
   Assert(0,IsSubset(Intersection(R,A),Z) and ClosureGroup(B,Z)<>Q);
   if not IsSubset(B,Z) then
    st[5]:=st[5]+1;
    Assert(0,Index(A,T)>=2*Index(Z,Intersection(Z,B)));
   fi;
  od;
 od;
end;;
PhiRun4:=function(n,ids,cap)
 local t,i,P,st,a,count;
 t:=Runtime();st:=[0,0,0,0,0];count:=0;
 for i in ids do
  if Runtime()-t>cap then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);
  else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  a:=AbelianInvariants(P);
  if IsAbelian(P) or Maximum(a)<4 or Length(a)<3 or Length(a)>5 then continue;fi;
  count:=count+1;PhiScreen4(P,st);
 od;
 Print("phi ",n," visited ",count," [equalPhi,equalCentral,insideR,r1,moved] ",st,"\n");
end;;
for n4 in [16,32,64] do PhiRun4(n4,[1..NumberSmallGroups(n4)],20000);od;
for n4 in [128,256] do PhiRun4(n4,Archive2(n4),22000);od;
PhiRun4(512,Concatenation([[128,560],[256,1736],[256,3755]],List([0..99],i->1+9973*i)),26000);
