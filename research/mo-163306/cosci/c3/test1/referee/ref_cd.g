# Referee: independent tests of the commuting-pair (Chermak-Delgado) replacement
# lemmas used in H5.3-H5.7, on local sections of small 2-groups.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RB1:=X->Omega(Centre(X),2,1);;
RCD:=function(X,subs)
 local vals,m,mem,H,K;
 vals:=List(subs,A->Size(A)*Size(Centralizer(X,A)));
 m:=Maximum(vals);
 mem:=subs{Filtered([1..Length(subs)],i->vals[i]=m)};
 H:=First(mem,A->ForAll(mem,B->IsSubset(A,B)));
 K:=First(mem,A->ForAll(mem,B->IsSubset(B,A)));
 return rec(m:=m,mem:=mem,H:=H,K:=K);
end;;
RFail:=[];;
RChk:=function(ok,tag)
 if not ok then Add(RFail,tag); Print("FAIL ",tag,"\n"); fi;
end;;
RStats:=rec(groups:=0,idx2:=0,idx2strong:=0,idx4:=0,idx4strong:=0,elemK:=0,maxs:=0,fixidx:=0);;
RTestGroup:=function(X,tag)
 local subs,c,Y,cy,W,x,cosets,D,cd,a,i,e,F,mx,g,ok,Mx,j,strong,img,ix;
 subs:=AllSubgroups(X);
 c:=RCD(X,subs);
 RStats.groups:=RStats.groups+1;
 RChk(c.H<>fail and c.K<>fail and c.K=Centre(c.H),[tag,"CDbasic"]);
 # P3: an element outside H_X fixes a subgroup of index >= 4 of K_X
 if c.H<>X and IsAbelian(c.K) then
  for x in List(RightTransversal(X,c.H)) do
   if x in c.H then continue; fi;
   RStats.fixidx:=RStats.fixidx+1;
   RChk(Index(c.K,Centralizer(c.K,x))>=4,[tag,"fixidx"]);
  od;
 fi;
 # P4: localization when K_X is elementary abelian
 if IsElementaryAbelian(c.K) then
  RStats.elemK:=RStats.elemK+1;
  for e in [1,2] do
   F:=Filtered(subs,A->IsAbelian(A) and Exponent(A)<=2^e);
   a:=Maximum(List(F,Size)); mx:=Filtered(F,A->Size(A)=a);
   RStats.maxs:=RStats.maxs+Length(mx);
   RChk(ForAll(mx,A->IsSubset(c.H,A) and IsSubset(A,c.K)),[tag,"local",e]);
  od;
 fi;
 # P1: index-two sections Y with W = Omega1 Z(Y)
 for Y in Filtered(MaximalSubgroups(X),y->true) do
  W:=RB1(Y); x:=First(GeneratorsOfGroup(X),g->not g in Y);
  ix:=Index(W,Centralizer(W,x));
  if ix<2 then continue; fi;
  RStats.idx2:=RStats.idx2+1;
  cy:=RCD(Y,Filtered(subs,A->IsSubset(Y,A)));
  RChk(cy.m=c.m and Intersection(c.H,Y)=cy.H and ClosureGroup(c.K,W)=cy.K
       and Index(c.H,cy.H)=Index(cy.K,c.K) and Index(c.H,cy.H)<=2,[tag,"idx2"]);
  if ix>=4 then
   RStats.idx2strong:=RStats.idx2strong+1;
   RChk(Set(cy.mem)=Set(c.mem),[tag,"idx2strong"]);
  fi;
 od;
 # P2: index-four sections D with X/D = C2^2 and W = Omega1 Z(D)
 for D in NormalSubgroups(X) do
  if Index(X,D)<>4 or not IsSubset(D,FrattiniSubgroup(X)) then continue; fi;
  W:=RB1(D);
  Mx:=Filtered(MaximalSubgroups(X),y->IsSubset(y,D));
  cosets:=List(Mx,y->First(GeneratorsOfGroup(y),g->not g in D));
  if ForAny(cosets,g->g=fail) then continue; fi;
  if not ForAll(cosets,g->Index(W,Centralizer(W,g))>=2) or Index(W,Centralizer(W,X))<4 then continue; fi;
  RStats.idx4:=RStats.idx4+1;
  cd:=RCD(D,Filtered(subs,A->IsSubset(D,A)));
  RChk(cd.m=c.m and Intersection(c.H,D)=cd.H and ClosureGroup(c.K,W)=cd.K
       and Index(c.H,cd.H)=Index(cd.K,c.K),[tag,"idx4"]);
  strong:=ForAll(cosets,g->Index(W,Centralizer(W,g))>=4);
  if strong then
   RStats.idx4strong:=RStats.idx4strong+1;
   RChk(ForAll(c.mem,A->Index(A,Intersection(A,D))<>2),[tag,"noline"]);
  fi;
 od;
end;;
RRun:=function(n,ids,limit)
 local t,i,X;
 t:=Runtime();
 for i in ids do
  if Runtime()-t>limit then break; fi;
  X:=SmallGroup(n,i);
  if IsAbelian(X) then continue; fi;
  RTestGroup(X,[n,i]);
 od;
 Print("order ",n," stats ",RStats," fails ",Length(RFail)," ms ",Runtime()-t,"\n");
end;;
RRun(32,[1..51],60000);
RRun(64,[1..267],180000);
RRun(128,List([0..60],j->1+38*j),200000);
RRun(256,List([0..40],j->7+1301*j),200000);
Print("TOTAL fails ",RFail,"\n");
