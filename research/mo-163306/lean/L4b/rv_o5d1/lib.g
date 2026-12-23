SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RvCD := function(X)
  local pi,Q,reps,best,m,w,Y;
  pi:=NaturalHomomorphismByNormalSubgroup(X,Centre(X));
  Q:=Image(pi);
  reps:=List(ConjugacyClassesSubgroups(Q),c->PreImage(pi,Representative(c)));
  m:=0; best:=fail;
  for Y in reps do
    w:=Size(Y)*Size(Centralizer(X,Y));
    if w>m or (w=m and Size(Y)>Size(best)) then m:=w; best:=Y; fi;
  od;
  return rec(m:=m,H:=best,K:=Centralizer(X,best));
end;;
RvOmegaZ := X->Subgroup(X,Filtered(Elements(Centre(X)),z->z^2=One(X)));
Scr := function(n,ids)
  local c,i,P,subs,M,N,D,S,U,hs,cM,cN,plane,middle,G3,hb,cD,A;
  c:=rec(conf:=0,iso:=0,hs:=0,plane_hs:=0,pmh:=0,claimA:=0,full:=0);
  for i in ids do
    P:=SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    subs:=Filtered(NormalSubgroups(P),X->Index(P,X)=4);
    for M in Filtered(subs,X->IsCyclic(P/X)) do
      for N in Filtered(subs,X->not IsCyclic(P/X)) do
        D:=Intersection(M,N);
        if Index(M,D)<>4 then continue; fi;
        c.conf:=c.conf+1;
        if IdGroup(M)<>IdGroup(N) then continue; fi;
        c.iso:=c.iso+1;
        S:=RvOmegaZ(D); U:=RvOmegaZ(M);
        hs:=Index(S,Intersection(S,U))>=4;
        if not hs then continue; fi;
        c.hs:=c.hs+1;
        cM:=RvCD(M);
        plane:=ClosureGroup(cM.H,N)=P;
        if not plane then continue; fi;
        c.plane_hs:=c.plane_hs+1;
        cD:=RvCD(D); A:=Intersection(cM.H,D);
        if cD.m=cM.m and cD.H=A and cD.K=ClosureGroup(cM.K,S) and IsSubset(A,cM.K) then
          c.claimA:=c.claimA+1;
        else Print("CLAIM-A FAIL ",[n,i],"\n"); fi;
        cN:=RvCD(N);
        middle:=Index(ClosureGroup(cN.H,D),D)=2;
        if not middle then continue; fi;
        c.pmh:=c.pmh+1;
        Print("PLANE+HS+MIDDLE ",[n,i]," M=",IdGroup(M),"\n");
        G3:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
        hb:=ForAll(G3,G->IsSubset(cN.H,RvCD(G).H));
        if hb then c.full:=c.full+1; Print("ALL HYPOTHESES ",[n,i],"\n"); fi;
      od;
    od;
  od;
  Print(n," ",ids[1],"..",ids[Length(ids)],": ",c,"\n");
end;;
