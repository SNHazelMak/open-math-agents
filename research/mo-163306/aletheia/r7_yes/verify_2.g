SizeScreen([4000,24]);;
LoadPackage("smallgrp");; LoadPackage("io");;
StartV2:=IO_gettimeofday().tv_sec;;
CheckV2:=function(b,s) if not b then Error(s); fi; end;;
CountV2:=function(X,r) return Number(AsList(X),x->IsOne(x^r)); end;;
TestV2:=function(P,D,N,Ms,Gs,perm)
  local M0,M,b,z,k,diff,n;
  CheckV2(Length(Set(List(Gs,IdGroup)))=1,"1: overgroups");
  CheckV2(SortedList(List(Cycles(perm,[1..4]),Length))=[1,3],"2: action");
  M0:=Ms[First([1..4],i->i^perm=i)];
  CheckV2(IdGroup(M0)<>IdGroup(N),"3: unexpected small witness (fixed)");
  z:=First(AsList(N),x->not x^2 in D);
  CheckV2(CountV2(RightCoset(D,z),2)=0,"4: order");
  for M in Difference(Ms,[M0]) do
    b:=First(AsList(M0),x->not x in M);
    CheckV2(b*z^2 in M,"4: graph");
    for k in [0..LogInt(Exponent(P),2)] do
      n:=2^k;
      diff:=CountV2(RightCoset(D,b),n)+2*CountV2(RightCoset(D,b*z^2),n)
            -CountV2(RightCoset(D,z^2),n)-2*CountV2(RightCoset(D,z),n);
      CheckV2(diff=CountV2(M,n)-CountV2(N,n),"4: counts");
    od;
    CheckV2(IdGroup(M)<>IdGroup(N),"unexpected small witness (moved)");
  od;
end;;

QuotV2:=function()
  local Q,subs,N,Ms,Gs,A,U,g,ct;
  Q:=AbelianGroup([4,2,2]); subs:=List(ConjugacyClassesSubgroups(Q),Representative);
  A:=AutomorphismGroup(Q); ct:=0;
  for N in Filtered(subs,X->IsCyclic(X) and Size(X)=4) do
    Ms:=Filtered(subs,X->Size(X)=4 and Size(Intersection(N,X))=1 and IsCyclic(Q/X));
    CheckV2(Length(Ms)=4 and Set(Ms)=Set(Filtered(MaximalSubgroups(Omega(Q,2,1)),
             X->Size(Intersection(X,N))=1)),"2: complements");
    Gs:=Filtered(subs,X->Size(X)=8 and IsSubset(X,N));
    U:=Stabilizer(A,N,function(X,a) return Image(a,X); end);
    for g in AsList(Action(U,Concatenation(Ms,Gs),function(X,a) return Image(a,X); end)) do
      if 5^g<>5 and 5^(g^3)=5 then
        CheckV2(Number([1..4],i->i^g=i)=1,"2: unique fixed complement"); ct:=ct+1;
      fi;
    od;
  od;
  Print("Q: all four N; cycling induced permutations=",ct,"\n");
end;;

FamilyV2:=function(n)
  local i,B,A,F,p,U,al,d,Y,H,a,h,j,S,e,m,w,q,D,P,z,V,b,c,t,N,M,M0,Ms,Gs,
        r,s,l,Nd,Md,PD,W,faithful;
  r:=0; s:=0; l:=0; faithful:=0; F:=AlternatingGroup(4);
  for i in [1..NrSmallGroups(n)] do
    B:=SmallGroup(n,i); A:=AutomorphismGroup(B);
    for p in AllHomomorphismClasses(F,A) do
      U:=Image(p);
      for al in List(ConjugacyClasses(Centralizer(A,U)),Representative) do
        if 8 mod Order(al)<>0 then continue; fi;
        for d in AsList(B) do
          if not (Image(al,d)=d and ForAll(GeneratorsOfGroup(U),u->Image(u,d)=d)
            and ForAll(GeneratorsOfGroup(B),x->Image(al^4,x)=x^d)) then continue; fi;
          if IO_gettimeofday().tv_sec-StartV2>340 then
            Print("bounded at ",n,",",i," tested=",s,"\n"); return;
          fi;
          Y:=CyclicGroup(IsPermGroup,4*Order(d)); H:=DirectProduct(Y,F);
          a:=Image(Embedding(H,1),GeneratorsOfGroup(Y)[1]); j:=Embedding(H,2);
          h:=GroupHomomorphismByImages(H,A,Concatenation([a],List(GeneratorsOfGroup(F),x->Image(j,x))),
                              Concatenation([al],List(GeneratorsOfGroup(F),x->Image(p,x))));
          S:=SemidirectProduct(H,h,B); e:=Embedding(S,1); m:=Embedding(S,2);
          w:=Image(e,a)^4/Image(m,d);
          CheckV2(w in Centre(S) and Order(w)=Order(d) and Size(Intersection(Group(w),Image(m)))=1,"6: central relation");
          q:=NaturalHomomorphismByNormalSubgroup(S,Group(w));
          D:=Image(q,Image(m)); z:=Image(q,Image(e,a));
          b:=Image(q,Image(e,Image(j,(1,2)(3,4)))); c:=Image(q,Image(e,Image(j,(1,3)(2,4))));
          t:=Image(q,Image(e,Image(j,(1,2,3)))); V:=Group(b,c);
          P:=ClosureGroup(D,[z,b,c]); N:=ClosureGroup(D,z); M:=ClosureGroup(D,[b*z^2,c]); M0:=ClosureGroup(D,V);
          Ms:=[M0,M,M^t,M^(t^2)]; Gs:=List([b,c,b*c],x->ClosureGroup(N,x));
          CheckV2(Size(D)=n and Size(P)=16*n and z^4=Image(q,Image(m,d)) and IsAbelian(P/D)
            and AbelianInvariants(P/D)=[2,2,4] and P^t=P and N^t=N and D^t=D and
            Set(Orbit(Group(t),Gs[1]))=Set(Gs) and Length(Set(Gs))=3,"6: quotient and cycle");
          CheckV2(Length(Set(Ms))=4 and M0^t=M0 and ForAll(Ms,X->Intersection(X,N)=D and IsCyclic(P/X)),"2: all four");
          TestV2(P,D,N,Ms,Gs,(2,3,4));
          Nd:=DerivedSubgroup(N); Md:=DerivedSubgroup(M); PD:=DerivedSubgroup(P);
          CheckV2(Nd=ClosureGroup(DerivedSubgroup(D),CommutatorSubgroup(D,Group(z))) and
            IsNormal(P,Nd) and Nd^t=Nd and IsAbelian(D/Nd) and PD=ClosureGroup(Md,Nd)
            and PD=ClosureGroup(Nd,CommutatorSubgroup(D,V)),"7: unconditional derived identities");
          if Size(Md)=Size(Nd) then
            CheckV2(Index(Nd,Intersection(Md,Nd))=Index(PD,Nd),"7: index"); l:=l+1;
          fi;
          if not IsSubset(Nd,CommutatorSubgroup(D,V)) then
            W:=D/Nd; faithful:=faithful+1;
            CheckV2(Size(W)>=8 and (Size(W)<>8 or IsElementaryAbelian(W)),"7: faithful W");
          fi;
          if IsOne(d) then
            r:=r+1;
            if Order(al)<=2 then CheckV2(IdGroup(M)=IdGroup(M0),"5: small action"); fi;
            CheckV2(AbelianInvariants(N)=SortedList(Concatenation(AbelianInvariants(D/Nd),[4])) and
              AbelianInvariants(M)=SortedList(Concatenation(AbelianInvariants(D/Md),[2,2])),"7: F1 abelianizations");
          fi;
          CheckV2(IdGroup(M)<>IdGroup(N),"5/7/8: unexpected witness");
          s:=s+1;
        od;
      od;
    od;
  od;
  Print("P=",16*n," all=",s," split=",r," equal derived orders=",l," V nontrivial on W=",faithful,"\n");
end;;

SampleV2:=function(n,first,last)
  local Q,id,P,epi,D,U,N,Ms,Gs,g,ct,pairs,cyc,act,ab,tr;
  Q:=AbelianGroup([4,2,2]); ct:=0; pairs:=0; cyc:=0; act:=function(X,a) return Image(a,X); end;
  tr:=List(ConjugacyClassesSubgroups(Q),Representative);
  for id in [first..last] do
    if IO_gettimeofday().tv_sec-StartV2>305 then Print("bounded before ",id,"\n"); break; fi;
    P:=SmallGroup(n,id); ab:=AbelianInvariants(P);
    if Length(ab)<3 or Maximum(ab)<4 then continue; fi;
    for epi in GQuotients(P,Q) do
      D:=Kernel(epi); ct:=ct+1;
      for N in Filtered(tr,X->Size(X)=4 and IsCyclic(X)) do
        pairs:=pairs+1;
        Ms:=List(Filtered(tr,X->Size(X)=4 and Size(Intersection(X,N))=1),X->PreImage(epi,X));
        Gs:=List(Filtered(tr,X->Size(X)=8 and IsSubset(X,N)),X->PreImage(epi,X));
        N:=PreImage(epi,N);
        CheckV2(Length(Ms)=4 and ForAll(Ms,X->IsNormal(P,X) and Intersection(X,N)=D and IsCyclic(P/X)),"2: lifts");
        if Length(Set(List(Gs,IdGroup)))<>1 then continue; fi;
        U:=Stabilizer(Stabilizer(AutomorphismGroup(P),D,act),N,act);
        for g in AsList(Action(U,Concatenation(Ms,Gs),act)) do
          if 5^g<>5 and 5^(g^3)=5 then TestV2(P,D,N,Ms,Gs,g); cyc:=cyc+1; fi;
        od;
      od;
    od;
  od;
  Print("sample n=",n," last attempted=",id," kernels=",ct," pairs=",pairs," cycles=",cyc,"\n");
end;;
if IsBound(AuditDataV2) then
  for idV2 in [1121,2221,2327] do
    baseV2:=SmallGroup(128,idV2);
    Print("base=",idV2," nonabelian=",not IsAbelian(baseV2)," rank=",RankPGroup(baseV2),
          " |Aut|=",Size(AutomorphismGroup(baseV2)),"\n");
  od;
  Read("cand_f1_128_1617_1.g");
  rV2:=BuildF1_128(1617,1);
  Print("1617 counts including 1: ",List(rV2,X->CountV2(X,2)),
        " Omega sizes: ",List(rV2,X->Size(Omega(X,2,1))),"\n");
  Print("intermediate IDs: ",List(Filtered(MaximalSubgroups(rV2[2]),X->IsSubset(X,rV2[4])),IdGroup),"\n");
  Print("Aut(N) order: ",Size(AutomorphismGroup(rV2[3])),"\n");
elif IsBound(SampleInputV2) then
  for jobV2 in SampleInputV2 do CallFuncList(SampleV2,jobV2); od;
else
  QuotV2();
  for nV2 in [1,2,4,8,16] do FamilyV2(nV2); od;
fi;
QUIT;
