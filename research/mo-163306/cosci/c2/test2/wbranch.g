SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
WCheck2:=function(P,M,N,G,s)
 local D,w,T,A,Y,Z,z,H,F,f,y,C,L,V,g,R,all,off,q,K,K0,c0;
 D:=Intersection(M,N);w:=First(AsList(Soc2(N)),x->not x in D);
 if w=fail then return;fi;
 s[2]:=s[2]+1;T:=Omega(D,2,1); A:=Soc2(T);
 Y:=Soc2(Omega(M,2,1));Z:=Soc2(Omega(N,2,1));
 z:=First(AsList(Y),x->not x in D);
 Assert(0,z<>fail and Y=ClosureGroup(A,z) and Z=ClosureGroup(A,w));
 Assert(0,IsSubset(A,CommutatorSubgroup(Group(z),P)));
 y:=PositionProperty(G,g->z in g); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
 f:=CommutatorSubgroup(A,F);
 if IsTrivial(f) then
  s[3]:=s[3]+1;
  Assert(0,IsTrivial(CommutatorSubgroup(Y,H)));
  Assert(0,FrattiniSubgroup(DerivedSubgroup(G[y]))=FrattiniSubgroup(F));
  for g in G do
   if g=G[y] then continue;fi;
   K:=Intersection(g,M); K0:=DerivedSubgroup(K);
   Assert(0,FrattiniSubgroup(K0)=FrattiniSubgroup(H));
  od;
  if not IsTrivial(FrattiniSubgroup(F)) then s[4]:=s[4]+1;fi;
 fi;
 C:=Centralizer(D,A);L:=Centralizer(C,z);
 if not IsSubset(A,Soc2(M)) then return;fi;
 Assert(0,Centralizer(N,Z)=ClosureGroup(C,w));
 Assert(0,Index(C,L)<=2);
 if Index(C,L)=2 then
  s[5]:=s[5]+1;
  Assert(0,Soc2(D)=Soc2(M));
 fi;
 if C=D and not IsSubset(FrattiniSubgroup(N),CommutatorSubgroup(Group(z),D)) then
  s[8]:=s[8]+1;
  q:=CommutatorSubgroup(Group(z),D);
  Assert(0,Size(q)=2 and IsSubset(Centre(P),q) and A=Soc2(M));
  Assert(0,CommutatorSubgroup(Group(z),M)=q);
  Assert(0,IsTrivial(CommutatorSubgroup(F,Group(z))));
  c0:=CommutatorSubgroup(CommutatorSubgroup(Group(z),N),N);
  Assert(0,Size(c0)<=2 and IsSubset(Soc2(P),c0));
  Assert(0,CommutatorSubgroup(DerivedSubgroup(G[y]),G[y])=ClosureGroup(CommutatorSubgroup(F,N),c0));
  for g in G do
   if g=G[y] then continue;fi;
   K:=Intersection(g,M);
   Assert(0,CommutatorSubgroup(DerivedSubgroup(K),K)=CommutatorSubgroup(H,M));
  od;
 fi;
 R:=Soc2(P);if not IsSubset(D,R) or Centralizer(P,N)<>Centre(N) then return;fi;
 V:=List(G,Soc2);
 if Length(Set(V,Size))<>1 then return;fi;
 s[6]:=s[6]+1;
 Assert(0,V[y]=Intersection(Soc2(N),D));
 off:=Filtered(G,g->g<>G[y]);all:=ForAll(off,g->Inv2(g)>Inv2(N));
 if all then
  s[7]:=s[7]+1;
  Assert(0,ForAll(V,g->g=R));
  Assert(0,ForAll(G,g->IsSubset(A,Soc2(Omega(g,2,1)))));
  Assert(0,Size(CommutatorSubgroup(Group(w),P))=4);
 fi;
end;;
WSweep2:=function(n,ids,cap)
 local st,s,i,P,M,N,G,a,r,Ms,t;
 st:=Runtime();s:=List([1..8],j->0);
 for i in ids do
  if Runtime()-st>cap then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  s[1]:=s[1]+1;a:=AbelianInvariants(P);
  if Length(a)<3 or Length(a)>5 or not ForAny(a,x->x mod 4=0) or IsAbelian(P) then continue;fi;
  Ms:=EvKernelsToC4(P);t:=EvTriples(P);
  for r in t[2] do
   N:=r[1];if IsAbelian(N) then continue;fi;
   G:=t[1]{r[2]};
   for M in Ms do
    if IdGroup(M)=IdGroup(N) and ClosureGroup(M,N)=P then
     WCheck2(P,M,N,G,s);
    fi;
   od;
  od;
 od;
 Print("W order ",n," visited,escapeW,FcentralA,nontrivPhi,indexTwo,equal,allOutside,centralD ",s," cpu-ms ",Runtime()-st,"\n");
end;;
if not IsBound(SkipW2) then
 for n2 in [16,32,64,128] do WSweep2(n2,Archive2(n2),38000);od;
 WSweep2(256,Concatenation([1736],Difference(Archive2(256),[1736])),63000);
 WSweep2(512,Concatenation([[128,560],[256,1736],[256,3755]],List([0..999],j->1+9973*j)),36000);
fi;
