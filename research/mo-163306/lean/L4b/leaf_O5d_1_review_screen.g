SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# CD top and bottom: a maximizing subgroup contains Z(X); the greatest
# member is the maximizer of largest order.
RvCD := function(X)
  local pi,Q,reps,best,m,w,Y,R;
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

RvCounts := rec(conf:=0,iso:=0,plane:=0,hs:=0,middle:=0,pm:=0,pmh:=0,
                full:=0,claimA:=0,cover:=0);

RvScreen := function(n,ids)
  local i,P,Phi,nsN,nsM,N,M,D,G3,cM,cN,cD,S,U,plane,middle,hs,hb,cG,G,
        A,C,ok;
  for i in ids do
    P:=SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    Phi:=FrattiniSubgroup(P);
    nsN:=Filtered(NormalSubgroups(P),X->Index(P,X)=4 and IsSubset(X,Phi));
    if IsEmpty(nsN) then continue; fi;
    nsM:=Filtered(NormalSubgroups(P),X->Index(P,X)=4 and IsCyclic(P/X));
    for N in nsN do for M in nsM do
      if ClosureGroup(M,N)<>P then continue; fi;
      RvCounts.conf:=RvCounts.conf+1;
      if IdGroup(M)<>IdGroup(N) then continue; fi;
      RvCounts.iso:=RvCounts.iso+1;
      D:=Intersection(M,N);
      cM:=RvCD(M); cN:=RvCD(N);
      plane:=ClosureGroup(cM.H,N)=P;
      middle:=Index(ClosureGroup(cN.H,D),D)=2;
      S:=RvOmegaZ(D); U:=RvOmegaZ(M);
      hs:=Index(S,Intersection(S,U))>=4;
      if plane then RvCounts.plane:=RvCounts.plane+1; fi;
      if hs then RvCounts.hs:=RvCounts.hs+1; fi;
      if middle then RvCounts.middle:=RvCounts.middle+1; fi;
      if plane and middle then RvCounts.pm:=RvCounts.pm+1; fi;
      if plane and hs then
        # one-sided replacement, needs only plane and hs (and M ~ N for m(D)=m(N))
        cD:=RvCD(D);
        A:=Intersection(cM.H,D); C:=ClosureGroup(cM.K,S);
        ok:=cD.m=cM.m and cD.H=A and cD.K=C and IsSubset(A,cM.K) and IsSubset(A,cN.K);
        if ok then RvCounts.claimA:=RvCounts.claimA+1;
        else Print("CLAIM-A FAIL ",[n,i]," ",IdGroup(M),"\n"); fi;
      fi;
      if not (plane and middle and hs) then continue; fi;
      RvCounts.pmh:=RvCounts.pmh+1;
      G3:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
      hb:=ForAll(G3,G->IsSubset(cN.H,RvCD(G).H));
      if hb then
        RvCounts.full:=RvCounts.full+1;
        Print("ALL LEAF HYPOTHESES HOLD: ",[n,i]," M=",IdGroup(M),"\n");
      fi;
    od; od;
  od;
  Print(n,": ",RvCounts,"\n");
end;;

for o in [16,32,64] do RvScreen(o,[1..NrSmallGroups(o)]); od;
RvScreen(128,[1..NrSmallGroups(128)]);
QUIT;
