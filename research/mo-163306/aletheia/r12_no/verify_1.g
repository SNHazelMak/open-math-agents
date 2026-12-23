SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
check12:=function(b,label) if not b then Error(label); fi; end;;
R12:=function(G) local U; U:=DerivedSubgroup(G);
  return ClosureGroup(CommutatorSubgroup(U,G),FrattiniSubgroup(U)); end;;

# Test the linear lemma independently by conjugating a Jordan involution.
modules12:=function(n)
  local G,k,p,q,I,phi,E,L,S,T,u,A,prof,seen,ct,im,src;
  G:=GL(n,2); I:=One(G); seen:=[]; ct:=0;
  for k in [1..QuoInt(n,2)] do
    p:=NullMat(n,n,GF(2)); for u in [1..k] do p[2*u-1][2*u]:=Z(2); od;
    for q in AsList(ConjugacyClass(G,p+I)) do
      q:=q-I;
      if p*q<>q*p or RankMat(p+q+p*q)<>k then continue; fi;
      T:=[p,q,p+q+p*q]; L:=Concatenation(p,q);
      for phi in GF(2)^n do
        if IsZero(phi) or not IsZero(L*phi) then continue; fi;
        E:=NullspaceMat(TransposedMat([phi]));
        S:=Concatenation(E*p,E*q); ct:=ct+1;
        prof:=[k,RankMat(L),RankMat(S),RankMat(p*q)]; AddSet(seen,prof);
        if prof[2]<2 or prof[3]=0 then continue; fi;
        check12(n>=4 and ForAll(T,a->not IsZero(E*a)),"L5/L6");
        check12(prof in [[1,2,2,0],[2,2,2,0],[2,3,1,1]] or
          (n=5 and prof in [[2,3,2,0],[2,3,3,1]]),"L6 profile");
        if k=1 then check12(IsZero(NullspaceMat(p)*q),"common kernel"); fi;
        if prof=[2,3,2,0] then
          check12(Number(T,a->RankMat(Concatenation(S,a))=2)=1,"row 8");
        fi;
        if prof=[2,3,1,1] then
          src:=First(I,a->not IsZero(a*phi));
          check12(RankMat([src,src*p,src*q,src*p*q])=4,"regular");
        fi;
      od;
    od;
  od;
  Print("L6 ",n," ",ct," ",seen,"\n");
end;;
for dim12 in [2..5] do modules12(dim12); od;

groups12:=function(n,ids,ms)
  local start,c,i,P,Phi,X,a,b,g,h,G,Z,S,U,H,m,gens,ns,msub,N,M,D,B,F,v,
        gs,elem,t,J,C,ig,out,L,W,ph,prof,R,Ng,idx,ab,common;
  start:=Runtime(); c:=ListWithIdenticalEntries(13,0);
  for i in ids do
    if Runtime()-start>ms then break; fi;
    P:=SmallGroup(n,i); c[1]:=c[1]+1;
    X:=DerivedSubgroup(P); Phi:=FrattiniSubgroup(P); gens:=GeneratorsOfGroup(P);
    for a in gens do for b in gens do
      h:=Comm(a,b); c[2]:=c[2]+1;
      check12((b*a)^2=b^2*a^2*h^a and Comm(a^2,b)=h^a*h
        and Comm(a,b^2)=h*h^b,"L3ab");
    od;od;
    if IsAbelian(X) and IsSubgroup(Centre(P),CommutatorSubgroup(X,P)) then
      c[3]:=c[3]+1; common:=Centralizer(X,P); U:=TrivialSubgroup(P);
      for m in gens do
        check12(IsSubgroup(Centralizer(X,m),common),"L3f L28");
        U:=ClosureGroup(U,CommutatorSubgroup(X,Group(m)));
        for a in GeneratorsOfGroup(X) do for b in gens do
          check12(Comm(a,m*b)=Comm(a,m)*Comm(a,b),"L3f second");
        od;od;
      od; check12(U=CommutatorSubgroup(X,P),"L3f product");
    fi;
    if not ForAny(AbelianInvariants(P),x->x>=4) or RankPGroup(P)<2 then continue; fi;
    gs:=MaximalSubgroups(P); ns:=[]; msub:=[];
    for G in gs do
      U:=FrattiniSubgroup(G);
      g:=First(AsList(P),x->not x in G and x^2 in U);
      if g<>fail then
        c[4]:=c[4]+1;
        check12(Phi=ClosureGroup(U,CommutatorSubgroup(G,Group(g))),"L3c");
      fi;
      g:=First(AsList(P),x->not x in G and x^2=One(P));
      if g<>fail then
        c[5]:=c[5]+1;
        check12(R12(P)=ClosureGroup(CommutatorSubgroup(X,G),FrattiniSubgroup(X))
          and X=ClosureGroup(DerivedSubgroup(G),CommutatorSubgroup(G,Group(g))),"L3e L15");
      fi;
      for U in MaximalSubgroups(G) do
        if not IsSubgroup(U,X) then continue; fi;
        if IsSubgroup(U,Phi) then
          if not U in ns then Add(ns,U); fi;
        else Add(msub,U); fi;
      od;
    od;
    if Length(msub)=0 then continue; fi;
    for N in ns do
      Ng:=Filtered(gs,g->IsSubgroup(g,N)); c[6]:=c[6]+1;
      check12(Length(Ng)=3 and Phi=Iterated(List(Ng,FrattiniSubgroup),ClosureGroup),"L3d");
      F:=DerivedSubgroup(N); B:=FrattiniSubgroup(N);
      check12(IsSubgroup(R12(P),R12(N)),"L15 monotonicity");
      ig:=IdGroup(N); prof:=fail;
      for M in msub do
        if IdGroup(M)<>ig then continue; fi;
        if prof=fail then prof:=List(Ng,g->Collected(List(AsList(g),Order))); fi;
        D:=Intersection(M,N);
        if Size(M)=2*Size(D) then
          c[7]:=c[7]+1; v:=ClosureGroup(M,N);
          check12(ForAll(Ng,g->g=v or prof[Position(Ng,g)]<>prof[Position(Ng,v)]),"L1");
        else
          c[8]:=c[8]+1;
          t:=First(AsList(N),x->not x^2 in D); H:=DerivedSubgroup(M); J:=Intersection(H,F);
          check12(t<>fail and RankPGroup(P)>=3 and Index(P,D)=16,"L1");
          out:=Filtered(AsList(P),x->not x in N and x^2=One(P));
          check12(ForAll(out,x->x in M or x*t^-2 in M),"L2c");
          if Intersection(B,D)=F then
            c[9]:=c[9]+1;
            check12(Index(ClosureGroup(H,B),B)=Index(F,J),"L32a");
          fi;
          if ForAll(Ng,g->ForAny(out,x->x in g)) then
            c[10]:=c[10]+1;
            check12(Index(N,ClosureGroup(D,B))=2 and ForAll(Ng,g->
              FrattiniSubgroup(g)=ClosureGroup(B,DerivedSubgroup(g))),"L5i");
          fi;
        fi;
        if Length(Set(prof))=1 then
          c[11]:=c[11]+1;
          if Length(Set(List(Ng,IdGroup)))=1 then
            c[12]:=c[12]+1;
            check12(RankPGroup(P)<=RankPGroup(N) and RankPGroup(N)>=4,"T4 C7");
            if n>=2048 then c[13]:=c[13]+1; fi;
            check12(n>=8192,"T11 T30");
          fi;
        fi;
      od;
    od;
  od;
  Print(n," ",c," ms=",Runtime()-start,"\n");
end;;
for ord12 in [16,32,64,128,256] do
  ids12:=[1..NrSmallGroups(ord12)];;
  if ord12=256 then ids12:=List([0..QuoInt(NrSmallGroups(256)-1,97)],j->1+97*j); fi;
  groups12(ord12,ids12, [15000,15000,50000,260000,85000][LogInt(ord12,2)-3]);
od;
Print("VERIFY DONE\n");
QUIT;
