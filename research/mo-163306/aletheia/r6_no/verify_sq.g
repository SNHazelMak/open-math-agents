## Round 6 NO: checks of Lemmas 2-5 (square descent, d(M')=2) on Case-2 configurations
## (P,M,N) with |M|=|N| (isomorphism NOT assumed; the lemmas do not use it).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check := function(ok,msg) if not ok then Print("FAIL ",msg,"\n"); Error("assertion failed"); fi; end;;
cnt := rec(cfg:=0, d2:=0, phieq:=0, allidx1:=0, allidx2:=0, mixed:=0, resid_T2:=0, resid_T2_centralKlein:=0, Tbig:=0);;
Sq := function(g) return g^2; end;;
TestCfg := function(P,M,N)
  local D,H,F,R,X,T,t,K,lifts,u,w,G,A,c,S,idx,dd,ok,xs,cx,cy,cxy,phi,all2,cen,kl;
  D:=Intersection(M,N); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
  cnt.cfg:=cnt.cfg+1;
  if IsCyclic(H) or IsCyclic(F) then return; fi;
  if Rank(H)<>2 or Rank(F)<>2 then return; fi;     # Rank = minimal number of generators for p-groups
  cnt.d2:=cnt.d2+1;
  T:=FrattiniSubgroup(H);
  if T<>FrattiniSubgroup(F) then return; fi;
  cnt.phieq:=cnt.phieq+1;
  if Size(T)>2 then cnt.Tbig:=cnt.Tbig+1; fi;
  R:=ClosureGroup(H,F); X:=DerivedSubgroup(P);
  # Lemma 2
  Check(IsSubset(T,CommutatorSubgroup(X,R)),"[X,R]<=T");
  Check(Agemo(R,2)=T,"R^2=T");
  Check(IsElementaryAbelian(FactorGroup(R,T)) or Size(R)=Size(T),"R/T elementary");
  t:=First(GeneratorsOfGroup(N),g->not g^2 in D);
  if t=fail then t:=First(N,g->not g^2 in D); fi;
  lifts:=Filtered(List(RightCosets(M,D),Representative),u->not u in D);
  Check(Length(lifts)=3,"three cosets");
  idx:=[]; all2:=true; cen:=[]; kl:=[];
  for u in lifts do
    G:=ClosureGroup(N,u); A:=DerivedSubgroup(G); c:=Comm(u,t);
    S:=Agemo(A,2);
    # Lemma 3
    Check(S=ClosureGroup(T,c^2),"Agemo(A_v)=T<c_u^2>");
    Add(idx,Index(S,T));
    Check(Index(S,T)<=2,"index<=2");
    # phi well defined on the coset uD (sample of lifts)
    for dd in List([1..6],i->Random(D)) do
      Check(c^2*(Comm(u*dd,t)^2)^-1 in T,"phi lift-independent");
    od;
    Add(cen, IsSubset(Centre(G),S)); Add(kl, IsElementaryAbelian(S));
  od;
  # Lemma 3 quadratic identity
  cx:=Comm(lifts[1],t); cy:=Comm(lifts[2],t); cxy:=Comm(lifts[1]*lifts[2],t);
  Check(cxy^2*(cx^2*cy^2*Comm(cy,cx))^-1 in T,"quadratic form");
  if ForAll(idx,i->i=1) then cnt.allidx1:=cnt.allidx1+1;
  elif ForAll(idx,i->i=2) then
    cnt.allidx2:=cnt.allidx2+1;
    # Lemma 4: beta injective, |X:R|=4
    Check(ForAll(lifts,u->not Comm(u,t) in R),"beta injective");
    Check(Index(X,R)=4,"|X:R|=4");
    if Size(T)=2 then
      cnt.resid_T2:=cnt.resid_T2+1;
      if ForAll(cen,b->b) and ForAll(kl,b->b) then cnt.resid_T2_centralKlein:=cnt.resid_T2_centralKlein+1; fi;
    fi;
  else cnt.mixed:=cnt.mixed+1; fi;
end;;
RunN := function(n,ids)
  local i,P,ns,Ms,Ns,M,N,tm;
  tm:=Runtime();
  for i in ids do
    P:=SmallGroup(n,i);
    if RankPGroup(P)>=3 and not IsAbelian(P) and Size(DerivedSubgroup(P))>=8 then
      ns:=NormalSubgroups(P);
      Ms:=Filtered(ns,M->Index(P,M)=4 and IsCyclic(FactorGroup(P,M)));
      Ns:=Filtered(ns,N->Index(P,N)=4 and IsSubset(N,FrattiniSubgroup(P)));
      for M in Ms do for N in Ns do
        if Size(ClosureGroup(M,N))=n then TestCfg(P,M,N); fi;
      od; od;
    fi;
  od;
  Print("n=",n," ids=",Length(ids)," ",cnt," ms=",Runtime()-tm,"\n");
end;;
RunN(64,[1..NrSmallGroups(64)]);
RunN(128,[1..NrSmallGroups(128)]);
RunN(256,Filtered([1..NrSmallGroups(256)],i->i mod 40=0));
QUIT;
