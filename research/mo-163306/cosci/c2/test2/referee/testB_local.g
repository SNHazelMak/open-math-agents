SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Referee tests of H2.5 (local linear part), H2.1/H2.2, H2.6 (local parts), own enumeration via GQuotients.
B1:=X->Omega(Centre(X),2,1);;
T1:=X->Subgroup(X,Filtered(AsList(X),x->Order(x)<=2));;
JJ:=X->ClosureGroup(CommutatorSubgroup(FrattiniSubgroup(X),X),FrattiniSubgroup(FrattiniSubgroup(X)));;
HasInvIn:=function(m,N) return ForAny(AsList(N),x->IsOne((m*x)^2)); end;;
Inv:=X->Number(AsList(X),x->IsOne(x^2));;
st:=rec();;
Bump:=function(s) if not IsBound(st.(s)) then st.(s):=0;fi; st.(s):=st.(s)+1; end;;
Fail:=function(s,P) Bump(Concatenation("FAIL_",s)); Print("FAIL ",s," ",IdGroup(P),"\n"); end;;
OneMarking:=function(P,M,N)
 local D,t,m,G,A,B,Q,k,triv,J,isoMN,R,U,W,L,ws,c,w,TD,I,TM,YY,z,y,Y,Z,C,hyp;
 D:=Intersection(M,N);
 if Index(P,D)<>16 then return;fi;
 Bump("case2");
 t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
 if t=fail then t:=First(AsList(N),x->not x^2 in D);fi;
 m:=Filtered(GeneratorsOfGroup(M),x->not x in D);
 m:=First(Combinations(m,2),p->not p[1]*p[2] in D);
 if m=fail then m:=First(Combinations(Filtered(AsList(M),x->not x in D),2),p->not p[1]*p[2] in D);fi;
 m:=[m[1],m[2],m[1]*m[2]];
 G:=List(m,x->ClosureGroup(N,x));
 A:=FrattiniSubgroup(M);B:=FrattiniSubgroup(N);Q:=FrattiniSubgroup(P);
 k:=Index(Q,B);
 triv:=List(m,x->ForAll(GeneratorsOfGroup(D),d->Comm(d,x) in B));
 if Size(A)=Size(B) then
  Bump("eqPhi");
  if k=2 then
   Bump("eqPhi_k2");
   J:=JJ(M);
   if not (A=Intersection(Q,D) and IsSubset(A,DerivedSubgroup(P)) and IsSubset(J,CommutatorSubgroup(Q,P))
      and JJ(P)=ClosureGroup(J,t^4)) then Fail("k2identities",P);fi;
   if not t^4 in J and not (Omega(Q,2,1)=Omega(A,2,1)) then Fail("k2omega",P);fi;
  fi;
  if ForAll(m,x->HasInvIn(x,N)) and Size(Set(G,g->Size(FrattiniSubgroup(g))))=1 then
   Bump("H25hyp");
   if ForAll(triv,x->x) then Fail("Snonzero",P);fi;
   if k>=4 then Bump("H25hyp_k4"); if ForAny(triv,x->x) then Fail("faithful",P);fi;fi;
   if k=2 and ForAny(triv,x->x) then Bump("k2_nonfaithful");fi;
  fi;
 fi;
 isoMN:=IdGroup(M)=IdGroup(N);
 if not isoMN then return;fi;
 Bump("iso");
 if ForAny(triv,x->x) then Bump("iso_nonfaithfulE");
   if k>=4 and Size(A)=Size(B) and ForAll(m,x->HasInvIn(x,N)) and Size(Set(G,g->Size(FrattiniSubgroup(g))))=1 then Fail("iso_nonfaithful",P);fi;
 fi;
 R:=B1(P);U:=B1(M);W:=B1(N);
 if not IsSubset(D,R) or Centralizer(P,N)<>Centre(N) then return;fi;
 Bump("iso_base");
 if Size(Set(G,g->Size(B1(g))))=1 then
  if not IsSubset(D,U) then
   Bump("H21_escU");
   L:=CommutatorSubgroup(CommutatorSubgroup(U,Group(t)),Group(t));
   ws:=List(m,x->Centralizer(W,x));
   if not (not IsSubset(D,W) and Index(W,R)=4 and Index(U,R)=4 and Size(Set(ws))=3 and ForAll(ws,x->Index(W,x)=2)
     and Size(L)=2 and ForAll(G,g->CommutatorSubgroup(W,g)=L)
     and IsSubset(Intersection(R,DerivedSubgroup(M),DerivedSubgroup(N)),L)) then Fail("H21",P);fi;
   if Size(Set(G,Inv))=1 then Fail("H22",P);fi;
  fi;
 fi;
 if IsSubset(D,U) and not IsSubset(D,W) then
  Bump("H26_escW");
  w:=First(AsList(W),x->not x in D);
  TD:=T1(D);I:=B1(TD);TM:=T1(M);YY:=B1(TM);
  if T1(N)<>ClosureGroup(TD,w) or Size(T1(N))<>2*Size(TD) then Fail("H26_TN",P);fi;
  if IsSubset(D,YY) then Fail("H26_YinD",P);return;fi;
  z:=First(AsList(YY),x->not x in D);
  if not (TM=ClosureGroup(TD,z) and YY=ClosureGroup(I,z) and IsSubset(I,CommutatorSubgroup(Group(z),P))) then Fail("H26_Y",P);fi;
  y:=PositionProperty(m,x->x*z in D or x in z*D);
  y:=PositionProperty(G,g->z in g);
  if not IsSubset(Centralizer(W,z),Intersection(W,D)) then Fail("H26_Wy",P);fi;
  Z:=B1(T1(N));C:=Centralizer(D,I);
  if Size(Centralizer(M,YY))<>Size(Centralizer(N,Z)) then Fail("H26_CMY",P);fi;
  if not IsSubset(I,U) then Fail("H26_UI",P);fi;
  if Centralizer(U,t)<>U then
   Bump("H26_tmovesU");
   if Centralizer(N,Z)<>ClosureGroup(C,w) then Fail("H26_CNZ",P);fi;
   if Index(C,Centralizer(C,z))>2 then Fail("H26_index",P);fi;
   if Index(C,Centralizer(C,z))=2 then Bump("H26_index2"); if B1(D)<>U then Fail("H26_BD",P);fi;fi;
  fi;
  if Size(Set(G,Inv))=1 then Bump("H26_eqinv");fi;
 fi;
end;;
RunB:=function(n,ids,cpu)
 local start,i,P,a,Ms,Ns,M,N,v;
 start:=Runtime();v:=0;
 for i in ids do
  if Runtime()-start>cpu then break;fi;
  P:=SmallGroup(n,i);v:=v+1;
  a:=AbelianInvariants(P);
  if Length(a)<3 or not ForAny(a,x->x mod 4=0) then continue;fi;
  Ms:=List(GQuotients(P,CyclicGroup(IsPcGroup,4)),Kernel);
  Ns:=List(GQuotients(P,ElementaryAbelianGroup(IsPcGroup,4)),Kernel);
  for M in Ms do for N in Ns do OneMarking(P,M,N);od;od;
 od;
 Print("n=",n," visited ",v," lastid ",i," cpu-ms ",Runtime()-start," stats ",st,"\n");
end;;
RunB(32,[1..51],20000);
RunB(64,[1..267],80000);
RunB(128,[1..2328],400000);
RunB(256,List([0..3000],j->1+((j*18691) mod 56092)),250000);
QUIT;
