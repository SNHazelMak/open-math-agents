SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

SocO7 := X -> Subgroup(X,Filtered(AsList(Centre(X)),a->a^2=One(X)));;
LayerO7 := function(X)
  local B;
  B:=SocO7(X);
  return Subgroup(X,Filtered(AsList(X),a->a^2 in B and
    ForAll(GeneratorsOfGroup(X),x->Comm(a,x) in B)));
end;;

# Count the fibres of restriction on breadth-one cosets. For a CD top these
# cosets are exactly the index-two CD points; we test the count more broadly.
FibresO7:=function(n,cap)
  local start,i,X,Z,cosets,a,Y,W,r,c,d,N,L,b,t,k,va,h,stats;
  start:=Runtime();stats:=[0,0,0,0];
  for i in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    X:=SmallGroup(n,i);Z:=Centre(X);
    if IsAbelian(X) then continue;fi;
    cosets:=List(RightTransversal(X,Z),x->[x,Set(AsList(X),g->Comm(x,g))]);
    cosets:=Filtered(cosets,q->Length(q[2])=2);
    for a in cosets do
      Y:=Centralizer(X,a[1]);W:=Centre(Y);
      if Index(W,Z)<>2 or ForAny(cosets,b->not b[1] in Y) then continue;fi;
      stats[1]:=stats[1]+1;
      r:=a[2];N:=RightTransversal(Y,W);
      for c in Set(cosets,q->q[2]) do
        L:=Filtered(cosets,q->q[2]=c);
        va:=Filtered(N,b->Set(AsList(Y),g->Comm(b,g))=c and
          (not IsSubgroup(Y,Centralizer(X,b)) or
           not IsSubgroup(Y,Centralizer(X,b*a[1]))));
        t:=Length(va);k:=Length(L);
        if c=r then
          stats[2]:=stats[2]+1;Assert(0,k=1+2*t);
          if t>0 then stats[3]:=stats[3]+1;fi;
        else
          stats[4]:=stats[4]+1;Assert(0,k=t);
        fi;
      od;
    od;
  od;
  Print("fibres ",n," [points, same, same-nonempty, different] ",stats,"\n");
end;;

# No kernel or overgroup isomorphisms imposed. P/D = C4 x C2^2 comes
# from independent kernel choices. Check the squeeze and the line variant.
SqueezeO7:=function(n,cap)
  local start,id,P,Ms,Ns,M,N,D,S,E,U,W,R,k,stats,T,A,g;
  start:=Runtime();stats:=[0,0,0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    P:=SmallGroup(n,id);
    if Length(AbelianInvariants(P))<3 or Exponent(P/DerivedSubgroup(P))<4 then continue;fi;
    Ns:=Filtered(NormalSubgroups(P),X->Index(P,X)=4);
    Ms:=Filtered(Ns,X->IsCyclic(P/X));Ns:=Difference(Ns,Ms);
    for M in Ms do
      S:=LayerO7(M);U:=SocO7(M);
      for N in Ns do
        D:=Intersection(M,N);
        if Index(M,D)<>4 then continue;fi;
        W:=SocO7(N);
        if not IsSubgroup(D,W) then continue;fi;
        E:=LayerO7(N);A:=Intersection(E,D);
        Assert(0,Index(E,A)<=2);stats[1]:=stats[1]+1;
        k:=Index(S,Intersection(D,S));
        if k=4 then
          stats[2]:=stats[2]+1;
          if not IsAbelian(M) then stats[3]:=stats[3]+1;fi;
          Assert(0,IsSubgroup(S,A) and 2*Size(E)<=Size(S));
          if 2*Size(E)=Size(S) then stats[4]:=stats[4]+1;fi;
        fi;
        if k=2 or k=4 then
          R:=Intersection(U,W);
          if ForAll(Filtered(AsList(S),g->not g in D),g->Centralizer(W,g)=R) then
            stats[5]:=stats[5]+1;
            Assert(0,ForAll(AsList(A),g->g^2 in R) and IsSubgroup(R,CommutatorSubgroup(A,D)));
            if W<>R then stats[6]:=stats[6]+1;fi;
          fi;
        fi;
      od;
    od;
  od;
  Print("squeeze ",n," [marked, full, full nonabelian M, sharp, line-or-full, moving W] ",stats,"\n");
end;;

# Small abelian normal supplements K and their index-four sections.
SmallO7:=function(n,cap)
  local start,id,M,U,S,K,T,D,v,A,k,g,d,f,stats;
  start:=Runtime();stats:=[0,0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    M:=SmallGroup(n,id);
    if IsAbelian(M) then continue;fi;
    U:=SocO7(M);S:=LayerO7(M);
    A:=NormalSubgroups(M);
    for K in Filtered(A,X->IsAbelian(X) and IsSubgroup(X,U) and Index(X,U)=8) do
      for D in Filtered(A,X->Index(M,X)=4 and IsElementaryAbelian(M/X) and IsSubgroup(X,U)) do
        T:=Intersection(K,D);
        if Index(T,U)<>2 or IsSubgroup(Centre(M),T) then continue;fi;
        stats[1]:=stats[1]+1;
        f:=CommutatorSubgroup(T,D);
        Assert(0,Size(f)=2 and IsSubgroup(U,f));
        if IsSubgroup(U,CommutatorSubgroup(K,M)) then
          stats[2]:=stats[2]+1;Assert(0,IsSubgroup(S,K));
        else
          stats[3]:=stats[3]+1;
          d:=First(AsList(D),g->not IsSubgroup(Centralizer(M,g),T));
          if not ForAll(AsList(D),g->IsSubgroup(Centralizer(M,g^2),K)) then continue;fi;
          stats[4]:=stats[4]+1;
          Assert(0,FrattiniSubgroup(T)=f and Exponent(K)=8);
          Assert(0,Subgroup(M,List(AsList(K),g->g^4))=f);
          Assert(0,Index(K,Intersection(K,S))=2);
          Assert(0,ForAll(AsList(K),g->(g^2 in U)=(Comm(g,d) in U)));
          if not IsElementaryAbelian(T) then stats[5]:=stats[5]+1;fi;
        fi;
      od;
    od;
  od;
  Print("small ",n," [rows, central, noncentral, square-trivial action, non-elementary T] ",stats,"\n");
end;;

for nO7 in [32,64] do FibresO7(nO7,25000);od;
for nO7 in [16,32,64,128] do SqueezeO7(nO7,25000);od;
for nO7 in [32,64,128] do SmallO7(nO7,25000);od;
QUIT;
