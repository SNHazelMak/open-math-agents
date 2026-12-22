SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
failures := 0;;
shown := rec();;
verify := function(ok, name, ctx)
  if not ok then
    failures := failures+1;
    Print("FAIL ",name," ",ctx,"\n");
  fi;
end;;
show := function(key, data)
  if not IsBound(shown.(key)) then
    shown.(key) := true;
    Print(key," ",data,"\n");
  fi;
end;;
profile := H -> List([1,2,4,8,16,32,64,128,256],i->Number(AsList(H),x->Order(x)=i));;
power := function(H,k) return Group(List(GeneratorsOfGroup(H),x->x^k)); end;;

check := function(n, ids, budget)
  local start,id,P,A,f,mapsM,mapsN,M,N,G,K,D,Q,qp,z,p,g,ms,ns,ps,gs,dp,i,ctx,
        maxs,DN,DM,R,s,a,b,c,elsK,elsN,elsM,elsD,t,k,u,v,w,e,pr,mins,es,
        H,U,W,num,proper,fixed,ab,expD,Gparts,cosets,alpha,beta,evenE,act,
        gmin,gm,gn,st,add;
  start := Runtime();
  st := rec(groups:=0,case1:=0,case2:=0,pair1:=0,pair2:=0,profile2:=0,
            isokernels:=0,m1:=0,central:=0,derived3:=0,derived3exp4:=0,e4:=0,
            order64nonabelian:=0,order64action:=0,quotientchange:=0,witness:=0);
  for id in ids do
    if Runtime()-start>budget then Print("SOFT LIMIT before ID ",id,"\n"); break; fi;
    P:=SmallGroup(n,id); ctx:=[n,id]; st.groups:=st.groups+1;
    A:=DerivedSubgroup(P); Q:=P/A;
    if Exponent(Q)<4 then continue; fi;
    f:=NaturalHomomorphismByNormalSubgroup(P,A);
    mapsM:=Set(List(GQuotients(Q,CyclicGroup(4)),q->PreImage(f,Kernel(q))));
    mapsN:=Set(List(GQuotients(Q,ElementaryAbelianGroup(4)),q->PreImage(f,Kernel(q))));
    if IsEmpty(mapsM) or IsEmpty(mapsN) then continue; fi;
    ps:=profile(P); elsK:=[]; maxs:=MaximalSubgroups(P); s:=FrattiniSubgroup(P);
    ms:=List(mapsM,profile);
    for N in mapsN do
      elsN:=AsList(N); ns:=profile(N); DN:=DerivedSubgroup(N);
      G:=Filtered(maxs,g->IsSubgroup(g,N));
      gs:=List(G,profile); Gparts:=List(G,g->Difference(AsList(g),elsN));
      verify(Length(G)=3 and Sum(gs)=ps+2*ns and
        ForAll(Combinations(G,2),x->Intersection(x[1],x[2])=N),"L1",ctx);
      fixed:=List(Gparts,g->Number(elsN,x->Comm(x,g[1]) in DN));
      ab:=List(G,g->Index(g,DerivedSubgroup(g)));
      verify(ab=2*fixed,"P14 size",ctx);
      act:=Number(fixed,x->x=Index(N,DN));
      verify(act in [0,1,3] and (act<>1 or Length(Set(ab))>1),"P14 action",ctx);
      for i in [1..Length(mapsM)] do
        M:=mapsM[i]; elsM:=AsList(M); D:=Intersection(M,N); elsD:=AsList(D);
        K:=First(maxs,g->IsSubgroup(g,M)); elsK:=AsList(K);
        verify(K=ClosureGroup(M,s) and Index(P,K)=2 and
          ForAll(Difference(AsList(P),elsK),x->x^2 in K and not x^2 in M and x^4 in M and Order(x) mod 4=0),"L2",ctx);
        if IsSubgroup(K,N) then
          st.case1:=st.case1+1;
          verify(ClosureGroup(M,N)=K and IdGroup(P/D)=[8,2] and K in G and
            ForAll(Filtered(G,g->g<>K),g->IsCyclic(g/D) and Index(g,D)=4),"L3 case1",ctx);
          if ms[i]=ns then
            st.pair1:=st.pair1+1;
            verify(ForAll([1..3],g->G[g]=K or gs[g]<>gs[Position(G,K)]),"T4",ctx);
          fi;
          continue;
        fi;
        st.case2:=st.case2+1;
        verify(ClosureGroup(M,N)=P and IdGroup(P/D)=[16,10] and not K in G and
          IsElementaryAbelian(M/D) and IsCyclic(N/D) and Index(P,s)>=8,"L3/C5 case2",ctx);
        verify(ClosureGroup(s,D)=Intersection(N,K) and
          (Index(P,s)<>8 or s=Intersection(N,K)) and
          ForAll(AsList(P),x->(x in K and x^2 in D) or (not x in K and x^2 in N and not x^2 in D)),"L6",ctx);
        DM:=DerivedSubgroup(M); R:=ClosureGroup(DM,DN);
        a:=First(elsN,x->not x^2 in D);
        b:=First(elsM,x->not x in D);
        c:=First(elsM,x->not x in ClosureGroup(D,b));
        u:=Comm(a,b); v:=Comm(a,c); w:=Comm(b,c);
        verify(IsNormal(P,R) and IsSubgroup(D,R) and IsSubgroup(R,CommutatorSubgroup(D,P)) and
          K=ClosureGroup(M,a^2) and IsSubgroup(R,DerivedSubgroup(K)) and
          ForAll(elsM,x->Comm(a,x)^2 in R) and A=ClosureGroup(ClosureGroup(R,u),v) and
          Exponent(A/R)<=2 and Index(A,R)<=4,"L9",ctx);
        if NilpotencyClassOfGroup(P)<=2 and Index(P,s)=8 then
          st.derived3:=st.derived3+1;
          if Exponent(A)>=4 then st.derived3exp4:=st.derived3exp4+1; fi;
          t:=List([b,c,b*c],x->DerivedSubgroup(ClosureGroup(N,x)));
          verify(P=Group(a,b,c) and A=Group(u,v,w)
            and D=ClosureGroup(A,Group(a^4,b^2,c^2)) and DN=Group(u^2,v^2,w^4)
            and DM=Group(u^4,v^4,w)
            and t=[Group(u,v^2,w^2),Group(u^2,v,w^2),Group(u*v,u^2,v^2,w^2)],"P12 formulas",ctx);
          if Exponent(A)>=4 and IdGroup(DM)=IdGroup(DN) then
            e:=Exponent(A)/2;
            verify(Length(Set(List(t,H->Size(power(H,e)))))>1,"P12 power obstruction",ctx);
          fi;
        fi;
        if ms[i]<>ns then continue; fi;
        st.pair2:=st.pair2+1;
        mins:=Minimum(List(Concatenation(Gparts),Order));
        if IdGroup(M)=IdGroup(N) then
          st.isokernels:=st.isokernels+1;
          if mins=2 then
            st.m1:=st.m1+1;
            show("ISOKERNEL_M1",[ctx,IdGroup(M),IdGroup(D),List(G,IdGroup),Size(DN),act]);
          fi;
          if IsAbelian(N) then st.central:=st.central+1; fi;
          verify(IsAbelian(N)=IsSubgroup(Centre(P),D) and
            (not IsAbelian(N) or IsAbelian(K)),"C10 equivalence",ctx);
          verify(n>32 or IsAbelian(N),"C13a premise",ctx);
          if n=64 then
            verify(Size(DN)<=2,"C13b premise",ctx);
            if not IsAbelian(N) then
              st.order64nonabelian:=st.order64nonabelian+1;
              if act<>3 then st.order64action:=st.order64action+1; fi;
              verify(DN=DM and act<>0 and (Length(Set(ab))>1 or IsSubgroup(DN,A)),
                "order64 reduction",ctx);
            fi;
          fi;
          if IdGroup(M/R)<>IdGroup(N/R) then
            st.quotientchange:=st.quotientchange+1;
            show("QUOTIENT_LOSS",[ctx,IdGroup(M),Size(R),IdGroup(M/R),IdGroup(N/R)]);
          fi;
          if ctx=[128,696] and Length(Set(List(G,AbelianInvariants)))=1 and Length(Set(List(G,IdGroup)))>1 then
            show("ABTYPE_COUNTEREXAMPLE",[ctx,IdGroup(M),List(G,IdGroup),List(G,AbelianInvariants)]);
          fi;
          if Length(Set(List(G,IdGroup)))=1 then st.witness:=st.witness+1; Print("WITNESS ",ctx,"\n"); fi;
        fi;
        if Length(Set(gs))<>1 then continue; fi;
        st.profile2:=st.profile2+1;
        show(Concatenation("PROFILE_",String(n),"_",String(id)),
          [ctx,IdGroup(M),IdGroup(N),List(G,IdGroup),mins,Size(DN),Size(DM),act]);
        verify(ForAll(Concatenation(Difference(elsM,elsD),Difference(elsN,elsD)),x->Order(x)>=mins)
          and ForAll(AsList(P),x->Order(x)>=mins or x in D)
          and ForAll(Difference(AsList(P),elsK),x->Order(x)>=2*mins),"L7ab",ctx);
        t:=List(Gparts,g->Number(g,x->Order(x)=mins));
        alpha:=List(Gparts,g->Number(g,x->Order(x)=mins and x in M));
        beta:=List(Gparts,g->Number(g,x->Order(x)=mins and x in K and not x in M));
        verify(Length(Set(t))=1 and t[1]>0 and t=alpha+beta and
          Sum(alpha)=Number(Difference(elsN,elsD),x->Order(x)=mins and x in K),"L7cd",ctx);
        es:=Filtered(AsList(P),x->Order(x)<=mins);
        verify(Size(Group(es))>Length(es) and ForAll(es,x->x in K),"P8",ctx);
        verify(not IsAbelian(K) and not (NilpotencyClassOfGroup(K)<=2 and
          (mins/2) mod Exponent(DerivedSubgroup(K))=0),"C8prime",ctx);
        verify(not (IsSubgroup(Centre(K),R) and (mins/2) mod Exponent(R)=0),"C11",ctx);
        if mins=2 and IsSubgroup(Centre(K),DerivedSubgroup(K)) and Exponent(DerivedSubgroup(K))<=2 then
          st.e4:=st.e4+1;
          evenE:=Filtered(elsK,x->Order(x)<=4); k:=Number(elsD,x->Order(x)<=4);
          verify(Size(Group(evenE))=Length(evenE) and ClosureGroup(D,Group(evenE))=K and
            Number(Difference(elsN,elsK),x->Order(x)<=4)=2*k,"E4 argument",ctx);
          z:=First(Difference(elsN,elsK),x->Order(x)=4 and x^2 in Centre(K));
          if z<>fail then
            verify(Number(elsD,x->x^2=One(P)) mod 3=0,"central involution obstruction",ctx);
          fi;
        fi;
        if IdGroup(M)=IdGroup(N) then
          verify(not IsAbelian(N) and (n<>64 or mins=2) and n>32,"C10/C13 obstruction",ctx);
        fi;
      od;
    od;
  od;
  Print("SUMMARY ",n," ",st," CPU ms=",Runtime()-start," failures=",failures,"\n");
end;;

check(16,[1..NrSmallGroups(16)],30000);
check(32,[1..NrSmallGroups(32)],45000);
check(64,[1..NrSmallGroups(64)],90000);
check(128,Union([78,696,1614,1615],[1093..1140]),75000);
check(256,Union([1..24],[1001..1024],[30001..30024],[56065..56092]),60000);
QUIT;
