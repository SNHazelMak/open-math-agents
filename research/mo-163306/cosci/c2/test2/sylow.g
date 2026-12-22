SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
Orbit2:=function(P,X)
 local E,A,H,els,S,C,Q,L,act,all;
 E:=Soc2(X); els:=AsList(E);
 A:=AutomorphismGroup(X);
 act:=f->PermList(List(els,x->Position(els,Image(f,x))));
 H:=Group(List(GeneratorsOfGroup(A),act),());
 C:=Group(List(GeneratorsOfGroup(P),g->PermList(List(els,x->Position(els,x^g)))),());
 Assert(0,IsSubgroup(H,C));
 Q:=SylowSubgroup(H,2);
 S:=First(AsList(H),h->IsSubgroup(Q^h,C));
 Assert(0,S<>fail); Q:=Q^S;
 L:=Filtered([1..Length(els)],i->ForAll(GeneratorsOfGroup(Q),g->i^g=i));
 all:=Filtered([1..Length(els)],i->ForAll(GeneratorsOfGroup(C),g->i^g=i));
 Assert(0,Set(els{all})=Set(AsList(Soc2(P))) and Length(L)>1 and IsSubset(all,L));
 return [E,els,H,C,Q,els{L},A,act];
end;;
Align2:=function(P,X,Y,st)
 local A,B,h,perm,m,J,L;
 Assert(0,IsNormal(P,X) and IsNormal(P,Y) and IdGroup(X)=IdGroup(Y));
 A:=Orbit2(P,X);B:=Orbit2(P,Y);
 h:=IsomorphismGroups(X,Y);Assert(0,h<>fail);
 perm:=PermList(List(A[2],x->Position(B[2],Image(h,x))));
 Assert(0,A[3]^perm=B[3]);
 m:=First(AsList(B[3]),g->A[5]^(perm*g)=B[5]);
 Assert(0,m<>fail and Set(A[6],x->B[2][Position(A[2],x)^(perm*m)])=Set(B[6]));
 J:=Soc2(P);
 if Size(J)=2 then
  st[3]:=st[3]+1;
  Assert(0,Set(A[6])=Set(B[6]) and IdGroup(FactorGroup(X,J))=IdGroup(FactorGroup(Y,J)));
 fi;
 L:=Intersection(J,DerivedSubgroup(P));
 if Size(L)=2 and not IsAbelian(X) then
  st[4]:=st[4]+1;
  Assert(0,IsSubset(DerivedSubgroup(X),L) and IsSubset(DerivedSubgroup(Y),L));
  Assert(0,Set(AsList(L),x->B[2][Position(A[2],x)^(perm*m)])=Set(AsList(L)));
 fi;
 if Set(A[2],x->x)=Set(B[2]) then st[5]:=st[5]+1;fi;
 if Size(J)>2 and not ForAny(AsList(B[3]),g->Set(AsList(J),x->B[2][Position(A[2],x)^(perm*g)])=Set(AsList(J))) then
  st[6]:=st[6]+1;
  if st[6]<3 then Print("not aligned n=",Size(P)," group ",st[7]," Xid ",IdGroup(X)," centre ranks ",List([J,A[1]],x->Log2Int(Size(x)))," fixed ",Length(A[6])," quotient ids ",List([X,Y],g->IdGroup(FactorGroup(g,J))),"\n");fi;
 fi;
end;;
Pair2:=function(n,ids,cpu,quota)
 local st,start,P,i,R,X,Y,G,q,h,t,done;
 st:=[0,0,0,0,0,0,0];start:=Runtime();
 for i in ids do
  if Runtime()-start>cpu or st[2]>=quota then break;fi;
  P:=SmallGroup(n,i);st[1]:=st[1]+1;st[7]:=i;
  if IsAbelian(P) or Length(AbelianInvariants(P))>5 then continue;fi;
  R:=Soc2(P);G:=Filtered(MaximalSubgroupClassReps(P),g->IsSubset(g,R) and not IsAbelian(g));
  done:=false;
  for q in Combinations(G,2) do
   X:=q[1];Y:=q[2];
   if IdGroup(X)<>IdGroup(Y) then continue;fi;
   if Soc2(X)=Soc2(Y) and Size(R)>2 then continue;fi;
   Align2(P,X,Y,st);st[2]:=st[2]+1;done:=true;break;
  od;
  if done then continue;fi;
  if not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue;fi;
  G:=Filtered(EvKernelsToC4(P),g->IsSubset(g,R) and not IsAbelian(g));
  if IsEmpty(G) then continue;fi;
  t:=EvTriples(P);
  for h in t[2] do
   Y:=h[1];if not IsSubset(Y,R) then continue;fi;
   X:=First(G,g->ClosureGroup(g,Y)=P and IdGroup(g)=IdGroup(Y));
   if X=fail then continue;fi;
   Align2(P,X,Y,st);st[2]:=st[2]+1;break;
  od;
 od;
 Print("order ",n," visited,pairs,cyclic,derived-cyclic,sameSoc,unalignable,lastID ",st," cpu-ms ",Runtime()-start,"\n");
end;;
if not IsBound(SkipPair2) then
for n2 in [16,32,64,128,256,512] do
 Pair2(n2,Set(List([0..1200],j->1+((j*9973) mod NumberSmallGroups(n2)))),58000,75);
od;
fi;
