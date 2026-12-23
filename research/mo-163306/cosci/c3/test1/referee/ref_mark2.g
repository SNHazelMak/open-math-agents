# Referee: global replacement statements of H5.1/H5.3/H5.5/H5.6 on non-escaping Case-2 markings
# (M kernel onto C4, N with P/N = C2^2, MN = P, U,W <= D, C_P(N) = Z(N)); isomorphism NOT required.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
B1:=X->Omega(Centre(X),2,1);;
RCD:=function(X,subs)
 local vals,m,mem,H,K;
 vals:=List(subs,A->Size(A)*Size(Centralizer(X,A)));
 m:=Maximum(vals);
 mem:=subs{Filtered([1..Length(subs)],i->vals[i]=m)};
 H:=First(mem,A->ForAll(mem,B->IsSubset(A,B)));
 K:=First(mem,A->ForAll(mem,B->IsSubset(B,A)));
 return rec(m:=m,mem:=mem,H:=H,K:=K);
end;;
Fails:=[];;
Chk:=function(ok,tag) if not ok then Add(Fails,tag); Print("FAIL ",tag,"\n"); fi; end;;
St:=rec(P:=0,mark:=0,d1:=0,d2:=0,r2d1:=0,s2:=0,ineq:=0,rcount:=[]);;
LogI:=function(A,B) return Log2Int(Index(A,B)); end;;
MarkTest:=function(P,M,N,G,tag,subs,cP)
 local D,U,W,R,S,Y,d,r,s,cN,cM,cD,cG,i,A,e,F,aN,aD,v,ok,h,x,fixW;
 D:=Intersection(M,N); U:=B1(M); W:=B1(N); R:=B1(P); S:=B1(D);
 Y:=List(G,B1);
 Chk(R=Intersection(U,W),[tag,"R=UW"]);
 Chk(ForAll(G,g->B1(g)=Centralizer(W,g)),[tag,"BGv"]);
 Chk(ForAll([[1,2],[1,3],[2,3]],c->Intersection(Y[c[1]],Y[c[2]])=R),[tag,"pairint"]);
 d:=List(G,g->LogI(W,Centralizer(W,g))); r:=LogI(W,R); s:=LogI(S,U);
 Chk(Maximum(d)<=r and r<=d[1]+d[2],[tag,"dr"]);
 Add(St.rcount,[d,r,s]);
 cN:=RCD(N,Filtered(subs,A->IsSubset(N,A)));
 # G_v -> N replacement (needs each d_v >= 1)
 if Maximum(d)>=1 then
  for i in Filtered([1..3],j->d[j]>=1) do
   cG:=RCD(G[i],Filtered(subs,A->IsSubset(G[i],A)));
   Chk(cG.m=cN.m and Intersection(cG.H,N)=cN.H and ClosureGroup(cG.K,W)=cN.K and Index(cG.H,cN.H)<=2,[tag,"GtoN",i]);
   if d[i]>=2 then Chk(Set(cG.mem)=Set(cN.mem),[tag,"GeqN",i]); fi;
  od;
  St.d1:=St.d1+1;
 fi;
 # M -> D replacement with S (needs d>=1 and s>=2)
 if Minimum(d)>=1 and s>=2 then
  St.s2:=St.s2+1;
  cD:=RCD(D,Filtered(subs,A->IsSubset(D,A)));
  cM:=RCD(M,Filtered(subs,A->IsSubset(M,A)));
  Chk(cM.m=cD.m and Intersection(cM.H,D)=cD.H and ClosureGroup(cM.K,S)=cD.K,[tag,"MtoD"]);
 fi;
 # P -> N replacement when r=2 and all d=1
 if r>=2 and Minimum(d)>=1 then
  St.r2d1:=St.r2d1+1;
  Chk(cP.m=cN.m and Intersection(cP.H,N)=cN.H and ClosureGroup(cP.K,W)=cN.K,[tag,"PtoN"]);
 fi;
 # H5.1 inequalities, e=1,2
 for e in [1,2] do
  F:=Filtered(subs,A->IsAbelian(A) and Exponent(A)<=2^e);
  aN:=Maximum(List(Filtered(F,A->IsSubset(N,A)),Size));
  aD:=Maximum(List(Filtered(F,A->IsSubset(D,A)),Size));
  for A in F do
   if IsSubset(N,A) then continue; fi;
   i:=PositionProperty(G,g->IsSubset(g,A));
   if i<>fail then St.ineq:=St.ineq+1; Chk(Size(A)*2^d[i]<=2*aN,[tag,"ext",e]); fi;
   if IsSubset(M,A) and Index(A,Intersection(A,D))=4 then
    St.ineq:=St.ineq+1; Chk(Size(A)*2^r<=4*aD,[tag,"plane",e]);
   fi;
  od;
 od;
 St.mark:=St.mark+1;
end;;
Scan:=function(n,ids,limit,cap)
 local t,i,P,R,Ms,tt,T,N,W,G,M,U,subs,cP,ab;
 t:=Runtime();
 for i in ids do
  if Runtime()-t>limit or St.mark>=cap then break; fi;
  P:=SmallGroup(n,i);
  ab:=AbelianInvariants(P);
  if Length(ab)<3 or Maximum(ab)<4 then continue; fi;
  St.P:=St.P+1;
  R:=B1(P);
  Ms:=Filtered(EvKernelsToC4(P),M->IsSubset(M,R));
  if IsEmpty(Ms) then continue; fi;
  tt:=EvTriples(P); subs:=fail; cP:=fail;
  for T in tt[2] do
   N:=T[1];
   if Centralizer(P,N)<>Centre(N) then continue; fi;
   W:=B1(N); G:=tt[1]{T[2]};
   for M in Ms do
    if ClosureGroup(M,N)<>P or not IsSubset(M,W) then continue; fi;
    U:=B1(M); if not IsSubset(N,U) then continue; fi;
    if subs=fail then subs:=AllSubgroups(P); cP:=RCD(P,subs); fi;
    MarkTest(P,M,N,G,[n,i],subs,cP);
   od;
  od;
 od;
 Print("order ",n," P ",St.P," marks ",St.mark," d>=1 ",St.d1," s>=2 ",St.s2," r2 ",St.r2d1," ineq ",St.ineq,
       " fails ",Length(Fails)," ms ",Runtime()-t,"\n");
 Print("  (d,r,s) patterns ",Collected(St.rcount),"\n");
end;;
Scan(64,[1..267],150000,400);
Scan(128,List([0..229],j->1+10*j),300000,2000);
Scan(256,List([0..399],j->3+140*j),250000,3000);
Print("TOTAL fails ",Fails,"\n");
