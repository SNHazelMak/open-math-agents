Read("cosci/c4/test1/lib.g");;
CyclicTest4:=function(p,D,st)
 local N,n,d,H,K,H0,K0,A,B,u,U,j,k,l,f,z;
 N:=p.P;n:=CD4(p,N);d:=CD4(p,D);
 st[1]:=st[1]+1;
 if n.m<>4*d.m or SizeBlist(n.H)<>2*SizeBlist(d.H) then return;fi;
 H:=Sub4(p,n.H);K:=Sub4(p,n.K);H0:=Sub4(p,d.H);K0:=Sub4(p,d.K);
 A:=Intersection(H,D);B:=Intersection(K,D);
 j:=Index(H,A);k:=Index(K,B);if k=1 then return;fi;
 st[2]:=st[2]+1;
 if j=2 then
  Assert(0,A=H0 and B=K0 and DerivedSubgroup(H)=DerivedSubgroup(H0));
  st[3]:=st[3]+1;
 fi;
 U:=Soc2(D);
 if Index(U,Centralizer(U,N))<>2 then return;fi;
 st[4]:=st[4]+1;
 Assert(0,k<>4);
 if j=4 then
  Assert(0,IsSubset(H0,A) and IsSubset(ClosureGroup(U,B),K0)
   and IsSubset(A,ClosureGroup(U,B)));
  st[5]:=st[5]+1;
 fi;
end;;
CycleRun4:=function(n,ids,cap)
 local i,X,a,t,st,seen,p,D;
 t:=Runtime();seen:=0;st:=[0,0,0,0,0];
 for i in ids do
  if Runtime()-t>cap then break;fi;
  if IsInt(i) then X:=SmallGroup(n,i);
  else X:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  a:=AbelianInvariants(X);if Maximum(a)<4 or Length(a)>5 or IsAbelian(X) then continue;fi;
  seen:=seen+1;p:=Polar4(X);
  for D in EvKernelsToC4(X) do CyclicTest4(p,D,st);od;
 od;
 Print("cyclic ",n," visited ",seen," [sections,escape,order2,rank1,mixed] ",st,"\n");
end;;
for n4 in [16,32,64] do CycleRun4(n4,[1..NumberSmallGroups(n4)],18000);od;
for n4 in [128,256,512] do
 ids4:=List(Filtered([1..51],j->not IsAbelian(SmallGroup(32,j))),j->[32,j]);
 if n4<512 then Append(ids4,Archive2(n4));else Append(ids4,List([0..60],i->1+9973*i));fi;
 CycleRun4(n4,ids4,35000);
od;
