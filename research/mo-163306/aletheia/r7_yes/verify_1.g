# Default: F1/F2. For a SmallGroups range set SAMPLE7:=[order,first,last]
# before reading; SMALLAB7 optionally caps the order of the abelianization.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
failedUnconditional:=0;;
if not IsBound(SMALLAB7) then SMALLAB7:=infinity; fi;
Check7 := function(ok, label)
  if not ok then Error(label); fi;
end;;

Count7 := function(X,k)
  return Number(AsList(X),x -> x^(2^k)=One(x));
end;;

Tests7 := function(P,D,N,cycle,ms,gs)
  local pi,A,M0,M,b,c,a,k,lhs,rhs,orders;
  Check7(Length(Set(List(gs,IdGroup)))=1,"L1");
  Check7(SortedList(List(Cycles(cycle,[1..4]),Length))=[1,3],"L2 permutation");
  M0:=ms[First([1..4],i->i^cycle=i)];
  Check7(IdGroup(M0)<>IdGroup(N),"L3 fixed kernel");
  pi:=NaturalHomomorphismByNormalSubgroup(P,D); A:=Image(pi,N);
  a:=First(AsList(A),x->Order(x)=4);
  for M in Difference(ms,[M0]) do
    c:=First(AsList(Image(pi,M0)),x->not IsOne(x) and x in Image(pi,M));
    b:=First(AsList(Image(pi,M0)),x->not IsOne(x) and x<>c);
    Check7(Image(pi,M)=Group(b*a^2,c),"L4 choice");
    orders:=List([b,b*a^2,a^2,a],x->List(AsList(RightCoset(D,PreImagesRepresentative(pi,x))),Order));
    for k in [0..LogInt(Exponent(P),2)] do
      lhs:=Number(orders[1],r->2^k mod r=0)+2*Number(orders[2],r->2^k mod r=0);
      rhs:=Number(orders[3],r->2^k mod r=0)+2*Number(orders[4],r->2^k mod r=0);
      Check7(Count7(M,k)-Count7(N,k)=lhs-rhs,"L4 equality criterion");
      if k=1 and lhs<>rhs then
        if failedUnconditional=0 then Print("L4 unconditional example: ",IdGroup(P)," left=",lhs," right=",rhs,"\n"); fi;
        failedUnconditional:=failedUnconditional+1;
      fi;
    od;
    Check7(IdGroup(M)<>IdGroup(N),"unexpected small witness");
  od;
end;;

OnGroups7 := function(X,g) return Image(g,X); end;;
Pairs7 := function(n,start,last)
  local i,P,ab,A,ap,D,da,ds,pi,Q,subs,om,cs,ns,N,ms,gs,U,rho,v,pairs,cyc,good,begin;
  pairs:=0; cyc:=0; good:=0; begin:=Runtime();
  for i in [start..last] do
    if Runtime()-begin>240000 or (n=256 and Runtime()-begin>60000) then
      Print("Next id ",i,"\n"); i:=i-1; break;
    fi;
    P:=SmallGroup(n,i); ab:=AbelianInvariants(P);
    if Length(ab)<3 or Maximum(ab)<4 then continue; fi;
    if Product(ab)>SMALLAB7 then continue; fi;
    ap:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P)); A:=Image(ap);
    if Size(A)=16 then ds:=[TrivialSubgroup(A)];
    else ds:=List(ConjugacyClassesSubgroups(A),Representative); fi;
    for da in ds do
      if Size(A)<>16*Size(da) or AbelianInvariants(A/da)<>[2,2,4] then continue; fi;
      D:=PreImage(ap,da);
      pi:=NaturalHomomorphismByNormalSubgroup(P,D); Q:=Image(pi);
      subs:=List(ConjugacyClassesSubgroups(Q),Representative);
      om:=Omega(Q,2,1);
      cs:=Filtered(subs,X->Size(X)=4 and IsCyclic(Q/X));
      ns:=Filtered(subs,X->Size(X)=4 and IsCyclic(X));
      for N in ns do
        pairs:=pairs+1;
        ms:=Filtered(cs,X->Size(Intersection(X,N))=1);
        Check7(Length(ms)=4 and Set(ms)=Set(Filtered(MaximalSubgroups(om),X->Size(Intersection(X,N))=1)),"L2 complements");
        gs:=List(Filtered(subs,X->Size(X)=8 and IsSubset(X,N)),X->PreImage(pi,X));
        if Length(Set(List(gs,IdGroup)))<>1 then continue; fi;
        good:=good+1; ms:=List(ms,X->PreImage(pi,X)); N:=PreImage(pi,N);
        U:=Stabilizer(AutomorphismGroup(P),D,OnGroups7);
        U:=Stabilizer(U,N,OnGroups7);
        if Size(U) mod 3<>0 then continue; fi;
        rho:=Action(U,Concatenation(ms,gs),OnGroups7);
        for v in AsList(rho) do
          if Length(Orbit(Group(v),5))<>3 then continue; fi;
          cyc:=cyc+1;
          Tests7(P,D,N,v,ms,gs);
        od;
      od;
    od;
  od;
  Print("Pairs ",n," through id ",i," configurations=",pairs," Gi_match=",good," cycles=",cyc," L4_unconditional_failures=",failedUnconditional,"\n");
end;;

Families7 := function(n)
  local i,D,A,F,phi,U,al,d,H,z,j,b,c,t,h,S,e,T,w,W,p,P,R,N,M,M0,gs,split,n1,n2;
  n1:=0; n2:=0;
  F:=AlternatingGroup(4);
  for i in [1..NrSmallGroups(n)] do
    D:=SmallGroup(n,i); A:=AutomorphismGroup(D);
    for phi in AllHomomorphismClasses(F,A) do
      U:=Image(phi);
      for al in List(ConjugacyClasses(Centralizer(A,U)),Representative) do
        if 8 mod Order(al)<>0 then continue; fi;
        for d in AsList(D) do
          if Size(U)<>12 and not IsOne(d) then continue; fi;
          if not ForAll(GeneratorsOfGroup(D),x->Image(al^4,x)=x^d) or Image(al,d)<>d or not ForAll(GeneratorsOfGroup(U),x->Image(x,d)=d) then continue; fi;
          split:=IsOne(d);
          H:=DirectProduct(CyclicGroup(IsPermGroup,4*Order(d)),F);
          z:=Image(Embedding(H,1),GeneratorsOfGroup(Source(Embedding(H,1)))[1]);
          j:=Embedding(H,2);
          h:=GroupHomomorphismByImages(H,A,Concatenation([z],List(GeneratorsOfGroup(F),x->Image(j,x))),Concatenation([al],List(GeneratorsOfGroup(F),x->Image(phi,x))));
          S:=SemidirectProduct(H,h,D); e:=Embedding(S,1); T:=Image(Embedding(S,2));
          z:=Image(e,z); b:=Image(e,Image(j,(1,2)(3,4))); c:=Image(e,Image(j,(1,3)(2,4))); t:=Image(e,Image(j,(1,2,3)));
          w:=z^4/Image(Embedding(S,2),d);
          W:=Group(w);
          Check7(IsSubset(Centre(S),W) and Size(W)=Order(d) and Size(Intersection(W,T))=1,"L6 central subgroup");
          p:=NaturalHomomorphismByNormalSubgroup(S,W);
          R:=Image(p,T); z:=Image(p,z); b:=Image(p,b); c:=Image(p,c); t:=Image(p,t);
          P:=ClosureGroup(R,[z,b,c]); N:=ClosureGroup(R,z);
          M:=ClosureGroup(R,[b*z^2,c]); M0:=ClosureGroup(R,[b,c]);
          gs:=List([b,c,b*c],x->ClosureGroup(N,x));
          Check7(Size(P)=16*n and z^4=Image(p,Image(Embedding(S,2),d)) and IsAbelian(P/R) and AbelianInvariants(P/R)=[2,2,4],"L6 quotient");
          Check7(P^t=P and R^t=R and N^t=N and Length(Orbit(Group(t),gs[1]))=3 and Set(Orbit(Group(t),gs[1]))=Set(gs),"L6 cycling");
          Check7(Length(Set(List(gs,IdGroup)))=1,"L1 families");
          Check7(Length(Set([M0,M,M^t,M^(t^2)]))=4 and M0^t=M0,"L2 families");
          Tests7(P,R,N,(2,3,4),[M0,M,M^t,M^(t^2)],gs);
          if split then
            n1:=n1+1;
            if Order(al)<=2 then Check7(IdGroup(M)=IdGroup(M0),"L5 small z action"); fi;
            if Size(U)<12 then Check7(IdGroup(M)<>IdGroup(N),"L5 nonfaithful"); fi;
          fi;
          if Size(U)=12 then n2:=n2+1; fi;
          Check7(IdGroup(M)<>IdGroup(N),"small witness");
        od;
      od;
    od;
  od;
  Print("Family ambient order ",16*n," split=",n1," F2 including split=",n2,"\n");
end;;
if IsBound(SAMPLE7) then
  Pairs7(SAMPLE7[1],SAMPLE7[2],SAMPLE7[3]);
else
  for n7 in [1,2,4,8,16] do Families7(n7); od;
fi;
QUIT;
