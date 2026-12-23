# Referee: independent CD-lattice tests of H2.1, H2.3 (length + cover), H2.7.
# CD lattice of X computed intrinsically in X (closure of element centralizers of X),
# not via the ambient polar lattice used by the author.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RCD:=function(X)
 local els,cs,lat,c,a,A,w,best,mem,H,K,sub,cen;
 els:=AsSSortedList(X);
 cs:=Set(els,x->BlistList(els,AsList(Centralizer(X,x))));
 lat:=[BlistList(els,els)];
 for c in cs do lat:=Union(lat,List(lat,a->IntersectionBlist(a,c)));od;
 best:=0;mem:=[];
 for a in lat do
  A:=Subgroup(X,ListBlist(els,a));w:=Size(A)*Size(Centralizer(X,A));
  if w>best then best:=w;mem:=[A];elif w=best then Add(mem,A);fi;
 od;
 SortBy(mem,Size);
 H:=Last(mem);K:=mem[1];
 Assert(0,ForAll(mem,A->IsSubset(H,A) and IsSubset(A,K)));
 Assert(0,Centralizer(X,H)=K and Centre(H)=K);
 return rec(X:=X,m:=best,mem:=mem,H:=H,K:=K);
end;;
# longest chain length in a set of subgroups between L and U (inclusive)
RLen:=function(mem,L,U)
 local ms,f,i,j;
 ms:=Filtered(mem,A->IsSubset(A,L) and IsSubset(U,A));SortBy(ms,Size);
 f:=[];
 for i in [1..Length(ms)] do
  f[i]:=0;
  for j in [1..i-1] do
   if Size(ms[j])<Size(ms[i]) and IsSubset(ms[i],ms[j]) then f[i]:=Maximum(f[i],f[j]+1);fi;
  od;
 od;
 return f[Length(ms)];
end;;
RST:=rec(h21hyp:=0,h21amb:=0,h21both:=0,len:=0,cover:=0,coverElemK:=0,h27:=0,h27cases:=[],planes:=0);;
# H2.1
RH21:=function(P,cp,N,G)
 local cn,cg,v,A,B,a,els,cents,lat,c,i;
 cn:=RCD(N);cg:=List(G,RCD);
 if not ForAll(cg,c->c.m=cn.m and c.H=cn.H) then return [cn,cg];fi;
 RST.h21hyp:=RST.h21hyp+1;
 Assert(0,cp.m=cn.m);
 for A in cp.mem do
  Assert(0,IsSubset(N,A) or ClosureGroup(N,A)=P);
  if not IsSubset(N,A) then RST.h21amb:=RST.h21amb+1;fi;
 od;
 # factor-four bound in each G_v for pairs with both coordinates exterior
 for v in [1..3] do
  els:=AsSSortedList(G[v]);
  cents:=Set(els,x->BlistList(els,AsList(Centralizer(G[v],x))));
  lat:=[BlistList(els,els)];
  for c in cents do lat:=Union(lat,List(lat,a->IntersectionBlist(a,c)));od;
  for a in lat do
   A:=Subgroup(G[v],ListBlist(els,a));B:=Centralizer(G[v],A);
   if not IsSubset(N,A) and not IsSubset(N,B) then
    Assert(0,4*Size(A)*Size(B)<=cn.m);RST.h21both:=RST.h21both+1;
   elif not IsSubset(N,A) or not IsSubset(N,B) then Assert(0,2*Size(A)*Size(B)<=cn.m);fi;
  od;
 od;
 return [cn,cg];
end;;
# H2.3 local: D normal in X with m(D)=m(X)
RH23:=function(X,cx,D)
 local cd,l,u,Q,g,S;
 cd:=RCD(D);
 if cd.m<>cx.m then return;fi;
 RST.len:=RST.len+1;
 Assert(0,Set(Filtered(cx.mem,A->IsSubset(A,cd.K) and IsSubset(cd.H,A)))=Set(cd.mem));
 u:=RLen(cx.mem,cd.H,cx.H);
 Assert(0,RLen(cx.mem,cx.K,cx.H)=RLen(cd.mem,cd.K,cd.H)+2*u);
 Assert(0,RLen(cx.mem,cx.K,cd.K)=u);
 if Index(cx.H,cd.H)=4 and u=1 then
  RST.cover:=RST.cover+1;
  Q:=cx.H/cd.H;Assert(0,IsElementaryAbelian(Q));
  S:=cd.K;
  Assert(0,IsElementaryAbelian(S/cx.K));
  for g in cx.H do
   if not g in cd.H then Assert(0,Centralizer(S,g)=cx.K);fi;
  od;
  if not IsElementaryAbelian(S) then RST.coverElemK:=RST.coverElemK+1;fi;
 fi;
end;;
# H2.7 single section
RH27:=function(P,cp,N,cn,cg,G)
 local W,R,ks,ratio,case;
 W:=Omega(Centre(N),2,1);R:=Intersection(W,Centre(P));
 if Index(W,R)<>2 or not ForAll(G,g->not IsSubset(Centralizer(P,W),g)) then return;fi;
 if not ForAll(cg,c->not IsSubset(N,c.H)) then return;fi;
 if not ForAll(cg,c->c.m=cn.m) then return;fi;
 RST.h27:=RST.h27+1;
 ks:=Set(cg,c->c.K);ratio:=cp.m/cn.m;
 # observational: [#distinct K_G, ratio, K_P=common K?, K_P N=P?]
 AddSet(RST.h27cases,[Length(ks),ratio,Length(ks)=1 and cp.K=ks[1],ClosureGroup(cp.K,N)=P]);
end;;
RRun:=function(n,ids,cap)
 local t,i,P,cp,ns,N,G,r,D,seen;
 t:=Runtime();seen:=0;
 for i in ids do
  if Runtime()-t>cap then break;fi;
  P:=SmallGroup(n,i);
  if IsAbelian(P) then continue;fi;
  seen:=seen+1;
  cp:=RCD(P);ns:=NormalSubgroups(P);
  for D in ns do if D<>P and D<>TrivialSubgroup(P) then RH23(P,cp,D);fi;od;
  for N in Filtered(ns,N->Index(P,N)=4 and IsElementaryAbelian(P/N)) do
   RST.planes:=RST.planes+1;
   G:=Filtered(ns,g->Index(P,g)=2 and IsSubset(g,N));
   r:=RH21(P,cp,N,G);
   RH27(P,cp,N,r[1],r[2],G);
  od;
 od;
 Print("order ",n," groups ",seen," last id ",i," ",RST," ms ",Runtime()-t,"\n");
end;;
RRun(16,[1..14],10000);
RRun(32,[1..51],60000);
RRun(64,[1..267],150000);
RRun(128,List([0..60],j->1+38*j),130000);
RRun(256,List([0..40],j->1+1301*j),100000);
