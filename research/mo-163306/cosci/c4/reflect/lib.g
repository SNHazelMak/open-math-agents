SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
ROOT:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";;
Read(Concatenation(ROOT,"evolve/evaluate.g"));;
B1:=X->Omega(Centre(X),2,1);;
T1:=X->Omega(X,2,1);;
St:=rec();; if not IsBound(DoH567) then DoH567:=true; fi;
Inc:=function(k) if IsBound(St.(k)) then St.(k):=St.(k)+1; else St.(k):=1; fi; end;;
Viol:=function(tag,n,i,data) local k; k:=Concatenation("VIOL_",tag); Inc(k);
  if St.(k)<=6 then Print("VIOL ",tag," ",n," ",i," ",data,"\n"); fi; end;;
MaxSig:=X->Collected(List(MaximalSubgroups(X),H->AbelianInvariants(H)));;
IdX:=function(X) if Size(X)<=256 then return IdGroup(X); else return [Size(X),AbelianInvariants(X),List(LowerCentralSeries(X),Size),Size(Centre(X))]; fi; end;;
Gam:=function(X,j) local l; l:=LowerCentralSeries(X); if j<=Length(l) then return l[j]; else return TrivialSubgroup(X); fi; end;;
AllEq:=l->Length(Set(l))=1;;

# n,i labels; P group.  opts: record of booleans for which tests to run
ScreenP:=function(P,n,i)
  local phiP,Ms,tr,invs,pairs,a,b,R,qh,Z2,els,sq,r,N,G,inG,inN,esc,f,S,dG,idG,isoG,M,K,D,inM,cnt,v4,c1,c2,mv,t,
        e2N,e2M,ok,dN,dM,Y,E,isoMN,zs,z,qv,I,YY,ZZ,w,yidx,cl,j,A,gv,L,sizes,ordG,ordX,m;
  if IsAbelian(P) then return; fi;
  phiP:=FrattiniSubgroup(P);
  Ms:=EvKernelsToC4(P);
  if Length(Ms)=0 then return; fi;
  tr:=EvTriples(P);
  els:=AsList(P);
  invs:=Filtered(els,x->Order(x)=2);
  pairs:=[];
  for a in [1..Length(invs)] do for b in [a+1..Length(invs)] do
    if invs[a]*invs[b]=invs[b]*invs[a] then Add(pairs,[a,b]); fi; od; od;
  R:=B1(P);
  qh:=NaturalHomomorphismByNormalSubgroup(P,Centre(P));
  Z2:=PreImage(qh,Centre(Image(qh)));
  sq:=List(els,x->x^2);
  cnt:=function(in1) return Number(in1,x->x); end;
  v4:=function(in1) return Number(pairs,p->in1[p[1]] and in1[p[2]])/3; end;
  for r in tr[2] do
    N:=r[1]; G:=tr[1]{r[2]};
    # ---- H1 (independent of M)
    if IsSubset(N,R) then
      Inc("H1_RinN");
      esc:=[];
      for gv in G do
        f:=NaturalHomomorphismByNormalSubgroup(gv,R);
        S:=PreImage(f,B1(Image(f)));
        Add(esc,not IsSubset(N,S));
      od;
      if ForAll(esc,x->x) then
        Inc("H1_allesc");
        if ClosureGroup(Z2,N)<>P then Viol("H1",n,i,[Size(N)]); fi;
      fi;
      if ForAll(G,gv->B1(gv)=R) then
        Inc("H1_BGeqR");
        sizes:=List(G,gv->Size(B1(gv/R)));
        if AllEq(sizes) then
          Inc("H1_BGeqR_eqsizes");
          if ForAny(esc,x->x) then Inc("H1_BGeqR_eqsizes_someesc"); fi;
          if not (ForAll(esc,x->x) or ForAll(esc,x->not x)) then Viol("H1mixed",n,i,esc); fi;
        fi;
      fi;
    fi;
    if IsAbelian(N) then continue; fi;
    inG:=List(G,gv->List(invs,x->x in gv));
    inN:=List(invs,x->x in N);
    dG:=List(G,RankPGroup);
    idG:=fail; isoG:=false;
    if Size(N)*2<=256 then idG:=List(G,IdGroup); isoG:=AllEq(idG); fi;
    if isoG then Inc("Giso_N"); fi;
    for M in Ms do
      if Size(ClosureGroup(M,N))<>Size(P) then continue; fi;
      Inc("mark");
      if isoG then Inc("mark_Giso"); fi;
      D:=Intersection(M,N);
      K:=ClosureGroup(M,phiP);
      t:=First(GeneratorsOfGroup(N),x->not x in K);
      if t=fail then t:=First(els,x->x in N and not x in K); fi;
      mv:=Filtered(List(RightTransversal(M,D)),x->not x in D);
      # order G as G_v aligned with mv
      ordG:=List(mv,x->First(G,gv->x in gv));
      inM:=List(invs,x->x in M);
      # ---- H5
      if DoH567 and AllEq(List(inG,cnt)) and AllEq(List(inG,v4)) then
        Inc("H5_cond");
        e2N:=v4(inN); e2M:=v4(inM);
        if e2M>e2N then Viol("H5",n,i,[e2M,e2N,isoG]); fi;
        if cnt(inM)=cnt(inN) and not IsAbelian(M) then Inc("H5v_cond"); if e2M>e2N then Viol("H5v",n,i,[e2M,e2N,cnt(inM),isoG,IdX(M),IdX(N)]); fi; fi;
        if e2M=e2N then
          Inc("H5_eq");
          c1:=List(mv,x->Number(invs,y->y*x^-1 in D));
          c2:=List(mv,x->Number(invs,y->y*(t^2*x)^-1 in D));
          if c1<>c2 then Viol("H5eq",n,i,[e2M,e2N,c1,c2]); fi;
        else Inc("H5_strict"); fi;
      fi;
      # ---- H6
      if DoH567 and AllEq(dG) then
        Inc("H6_cond");
        dN:=RankPGroup(N); dM:=RankPGroup(M);
        if dM>dN then Viol("H6",n,i,[dM,dN,dG[1],isoG]); fi;
        if not IsAbelian(M) and Index(M,DerivedSubgroup(M))=Index(N,DerivedSubgroup(N)) then Inc("H6v_cond");
          if dM>dN then Viol("H6v",n,i,[dM,dN,dG[1],isoG,IdX(M),IdX(N)]); fi;
          if dM=dN and Length(AbelianInvariantsMultiplier(N))<=Length(AbelianInvariantsMultiplier(M)) then Viol("H6bv",n,i,[dM,AbelianInvariantsMultiplier(M),AbelianInvariantsMultiplier(N),isoG,IdX(M),IdX(N)]); fi;
        fi;
        if dM=dN then
          Inc("H6_eq");
          if Length(AbelianInvariantsMultiplier(N))<=Length(AbelianInvariantsMultiplier(M)) then
            Viol("H6b",n,i,[dM,AbelianInvariantsMultiplier(M),AbelianInvariantsMultiplier(N),isoG]); fi;
        else Inc("H6_strict"); fi;
      fi;
      # ---- H7
      if DoH567 and isoG then
        Y:=List(mv,x->IdX(ClosureGroup(D,t*x)));
        E:=List(mv,x->IdX(ClosureGroup(D,[x,t^2])));
        if not AllEq(Y) then Viol("H7Y",n,i,[Y,idG]); fi;
        if not AllEq(E) then Viol("H7E",n,i,[E,idG]); fi;
      fi;
      isoMN:=false;
      if Size(M)<=256 then isoMN:=IdGroup(M)=IdGroup(N); else isoMN:=IdX(M)=IdX(N) and IsomorphismGroups(M,N)<>fail; fi;
      if not isoMN then continue; fi;
      Inc("MN");
      if isoG then Viol("WITNESS",n,i,[]); fi;
      # ---- H9
      if AllEq(List(G,MaxSig)) then Viol("H9",n,i,[idG]); fi;
      # ---- H11
      zs:=Filtered(AsList(B1(N)),x->not x in D);
      if Length(zs)>0 then
        Inc("H11_esc");
        for z in zs do
          qv:=List(G,gv->Number([1..Length(els)],k->sq[k]=z and els[k] in gv));
          if AllEq(qv) then Viol("H11",n,i,[qv,isoG,idG]); else Inc("H11_split"); fi;
        od;
      fi;
      # ---- H3
      I:=B1(T1(D)); YY:=B1(T1(M)); ZZ:=B1(T1(N));
      z:=First(AsList(YY),x->not x in D); w:=First(AsList(ZZ),x->not x in D);
      if z<>fail and w<>fail then
        Inc("H3_escW");
        if not IsSubset(Centre(D),I) then Inc("H3_noncentralI"); fi;
        if not (YY=ClosureGroup(I,z) and ZZ=ClosureGroup(I,w)) then Inc("H3_structfail"); else
        yidx:=PositionProperty(G,gv->z in gv);
        cl:=NilpotencyClassOfGroup(N);
        A:=I;
        for j in [3..cl] do
          A:=CommutatorSubgroup(A,N);
          if IsSubset(Gam(N,j),A) then
            Inc("H3_guard");
            if not IsSubset(Centre(D),I) then Inc("H3_guard_noncentralI"); fi;
            ok:=Gam(G[yidx],j)=Gam(N,j);
            for m in [1..3] do
              if m<>yidx then ok:=ok and Gam(M,j)=Gam(Intersection(M,G[m]),j); fi;
            od;
            if not ok then Viol("H3",n,i,[j,cl,Size(A),Size(Gam(N,j)),Size(Gam(G[yidx],j)),Size(Gam(M,j))]); fi;
          fi;
        od;
        fi;
      fi;
    od;
  od;
end;;

ScreenRange:=function(n,ids,cap)
  local st,i,P;
  st:=Runtime();
  for i in ids do
    if Runtime()-st>cap then Print("CAP reached at ",n," ",i,"\n"); break; fi;
    if IsInt(i) then P:=SmallGroup(n,i); else P:=i; fi;
    ScreenP(P,n,i);
  od;
  Print("DONE order ",n," cpu ",Runtime()-st," stats ",St,"\n");
end;;



