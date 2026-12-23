SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RefI := X -> Filtered(AsList(X),x -> Order(x)=2);;
RefT := X -> Subgroup(X,RefI(X));;
RefA := function(X)
  local inv;
  inv:=RefI(X);
  return Filtered(MaximalSubgroups(X),J->ForAll(inv,x->x in J));
end;;
RefC4 := function(X)
  local R,H,J;
  R:=[];
  if not ForAny(AbelianInvariants(X),a->a mod 4=0) then return R; fi;
  for H in MaximalSubgroups(X) do
    for J in MaximalSubgroups(H) do
      if IsNormal(X,J) and not IsSubset(J,FrattiniSubgroup(X)) then Add(R,J); fi;
    od;
  od;
  return R;
end;;
RefStats:=rec(n:=0,iso:=0,localOne:=0,isoOne:=0,pos:=0,isoPos:=0,fix:=0,
  balanced:=0,allA:=0,allB:=0,otherKernels:=0,noExt:=0,nonemptyS:=0);;
RefCheck := function(P,M,N,Gs,iso,verbose)
  local I,D,K,L,t,E,e,b,c,ia,ib,g,A,AM,AN,AG,U,ms,v,J,Jp,cyc,S,fixed,a,TP,st;
  st:=RefStats; st.n:=st.n+1;
  if iso then st.iso:=st.iso+1; fi;
  I:=RefI(P); D:=Intersection(M,N); t:=First(AsList(N),x->not x^2 in D);
  K:=ClosureGroup(M,t^2); L:=ClosureGroup(D,t^2);
  E:=List(Gs,g->Intersection(g,K));
  Assert(0,Index(P,K)=2 and Intersection(N,K)=L and AbelianInvariants(K/L)=[2,2]);
  Assert(0,Set(E)=Set(Filtered(MaximalSubgroups(K),J->IsSubset(J,L))));
  Assert(0,ForAll(I,x->x in K));
  e:=List(Gs,g->Number(I,x->x in g and not x in N));
  b:=Number(I,x->x in L and not x in D);
  c:=List(Gs,g->Number(I,x->x in g and x in M and not x in D));
  ia:=Length(RefI(M)); ib:=Length(RefI(N));
  Assert(0,(ia=ib)=(b=Sum(c)) and (not iso or ia=ib));
  Assert(0,Sum(e)=Length(I)-ib);
  if Size(P)<=128 and Length(Set(Gs,IdGroup))=1 then Assert(0,Length(Set(e))=1); fi;
  if ia=ib and ForAll(e,z->z=0) then
    st.noExt:=st.noExt+1;
    Assert(0,ForAll(Concatenation([M,N],Gs),X->RefT(X)=RefT(P)));
  fi;
  AN:=RefA(N); AM:=RefA(M); AG:=List(Gs,RefA);
  Assert(0,L in AN and (not iso or Length(AM)=Length(AN)));
  for v in [1..3] do
    Assert(0,E[v] in AG[v]);
    if e[v]>0 then
      A:=List(AG[v],J->Intersection(J,N));
      Assert(0,Length(Set(A))=Length(A) and IsSubset(AN,A));
      if Length(AN)=1 then Assert(0,AG[v]=[E[v]]); fi;
    fi;
  od;
  if Length(AN)=1 then
    st.localOne:=st.localOne+1;
    if iso then
      st.isoOne:=st.isoOne+1;
      Assert(0,Length(AM)=1 and IsNormal(K,AM[1]));
      if Size(P)<=128 then Assert(0,IdGroup(AM[1])=IdGroup(L)); fi;
    fi;
  fi;
  ms:=MaximalSubgroups(M);
  for J in ms do
    Assert(0,(J^(t^2)=J)=IsNormal(K,J));
    if IsNormal(K,J) then
      cyc:=not t^4 in J;
      Assert(0,(AbelianInvariants(K/J)=[4])=cyc);
      if cyc then st.fix:=st.fix+1; fi;
      if ia=ib and Length(I)>Length(RefI(D)) then Assert(0,not cyc); fi;
    fi;
  od;
  if Size(P)<=128 then
    S:=Filtered(ms,J->not t^4 in J and IdGroup(J)=IdGroup(L));
    fixed:=Filtered(S,J->J^(t^2)=J);
    Assert(0,(Length(S)-Length(fixed)) mod 2=0 and Set(S,J->J^(t^2))=Set(S));
    if Length(S)>0 then st.nonemptyS:=st.nonemptyS+1; fi;
    if iso and Length(AN)=1 then Assert(0,Length(S)=0 and t^4 in AM[1]); fi;
  fi;
  if iso and Size(P)<=128 then Assert(0,ForAny(I,x->not x in M)); fi;
  if ia=ib then
    st.balanced:=st.balanced+1;
    if Length(I)>Length(RefI(D)) then
      Assert(0,ForAny(I,x->not x in M));
      Assert(0,ForAll(Filtered(AM,J->IsNormal(K,J)),J->t^4 in J));
    fi;
  fi;
  if Minimum(e)>0 then
    st.pos:=st.pos+1; if iso then st.isoPos:=st.isoPos+1; fi;
    if ia=ib then
      TP:=RefT(P);
      Assert(0,ClosureGroup(TP,D)=K);
      if b>0 then
        st.allA:=st.allA+1;
        Assert(0,ClosureGroup(RefT(N),D)=L and ForAll([1..3],v->ClosureGroup(RefT(Gs[v]),D)=E[v]));
      else
        st.allB:=st.allB+1;
        Assert(0,RefT(M)=RefT(D) and RefT(N)=RefT(D));
        Assert(0,ForAll(I,x->x in D or (not x in M and not x in N)));
      fi;
      for J in RefC4(K) do
        st.otherKernels:=st.otherKernels+1;
        Jp:=ClosureGroup(J,FrattiniSubgroup(K));
        Assert(0,not IsSubset(M,J) and ClosureGroup(Jp,D)=K and IsSubset(Jp,TP));
      od;
    fi;
  fi;
  if verbose then
    Print("size ",Size(P)," aN,aM,aGi ",List(Concatenation([AN,AM],AG),A->Log(Length(A)+1,2)),
      " e ",e," iT ",b," iM ",c," TPD=K ",ClosureGroup(RefT(P),D)=K," K_ab ",AbelianInvariants(K),"\n");
  fi;
end;;
RefScan:=function(n)
  local i,P,Ms,maxi,N,Gs,M,iso,ix,types,typ,d,j,hist;
  hist:=[0,0,0];
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if Length(AbelianInvariants(P))<3 then continue; fi;
    Ms:=RefC4(P); if IsEmpty(Ms) then continue; fi;
    maxi:=MaximalSubgroups(P);
    types:=List(Ms,IdGroup);
    for ix in Combinations([1..Length(maxi)],2) do
      N:=Intersection(maxi[ix[1]],maxi[ix[2]]);
      typ:=IdGroup(N);
      if n>=128 and not typ in types then continue; fi;
      Gs:=Filtered(maxi,g->IsSubset(g,N));
      if Gs{[1,2]}<>maxi{ix} then continue; fi;
      for j in [1..Length(Ms)] do
        M:=Ms[j]; iso:=types[j]=typ;
        if n>=128 and not iso then continue; fi;
        if Size(Intersection(M,N))*16<>n then continue; fi;
        if iso then
          d:=Log(Length(RefA(N))+1,2); hist[d]:=hist[d]+1;
        fi;
        RefCheck(P,M,N,Gs,iso,false);
      od;
    od;
  od;
  Print("n=",n," iso by aN ",hist," cumulative ",RefStats,"\n");
end;;
