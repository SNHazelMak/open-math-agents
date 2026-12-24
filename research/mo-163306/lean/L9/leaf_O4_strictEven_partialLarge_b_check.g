SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
F9:=FrattiniSubgroup;;
C9:=CommutatorSubgroup;;
Prod9:=function(A,B) return ClosureGroup(A,B); end;;
Upper3:=function(M)
 local Z,j,p;
 Z:=TrivialSubgroup(M);
 for j in [1..3] do
  p:=NaturalHomomorphismByNormalSubgroup(M,Z);
  Z:=PreImage(p,Centre(Image(p)));
 od;
 return Z;
end;;
CheckKernels9:=function()
 local n,i,M,Z,B,U,S,E,G,V,T,D,r,p,a,b,u,c,d,s,x,y,t,L,f,h,K,lc,r4,n3,n4,J;
 r:=List([1..8],i->0);
 r4:=[0,0,0,0];
 for n in [8,16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if n=128 and not i in Concatenation([437..445],[2022..2025]) then continue;fi;
   M:=SmallGroup(n,i);
   if IsAbelian(M) or Exponent(Centre(M))>2 then continue;fi;
   Z:=Upper3(M);
   lc:=LowerCentralSeriesOfGroup(M);
   U:=Centre(M);
   if Length(lc)=5 then
    for D in MaximalSubgroups(M) do
     if not IsNormal(M,D) then continue;fi;
     n3:=C9(DerivedSubgroup(D),D);n4:=C9(n3,D);
     for b in Filtered(AsList(M),x->not x in D) do
      B:=NormalClosure(M,Subgroup(M,[b]));
      if not IsAbelian(B) then continue;fi;
      J:=C9(C9(B,D),D);
      Assert(0,Prod9(n3,J)=lc[3]);
      r4[1]:=r4[1]+1;
      if Exponent(J)<=2 then
       Assert(0,F9(lc[3])=F9(n3)); r4[2]:=r4[2]+1;
      fi;
      if Exponent(C9(B,D))<=2 then
       Assert(0,Exponent(J)<=2);
       r4[3]:=r4[3]+1;
      fi;
      if Size(J)>1 then r4[4]:=r4[4]+1;fi;
     od;
    od;
   fi;
   for B in NormalSubgroups(M) do
    if not IsAbelian(B) or not IsSubgroup(B,U) then continue;fi;
    S:=Prod9(U,Prod9(F9(B),C9(B,M)));
    E:=Subgroup(M,Filtered(AsList(B),b->ForAll(GeneratorsOfGroup(M),g->Comm(b,g) in U)));
    Assert(0,Size(C9(E,F9(M)))=1);
    if Exponent(M)<=8 and ForAll(AsList(S),x->Order(x)>2 or x in U) then
     Assert(0,IsSubgroup(E,S) and IsSubgroup(Z,B));
     r[1]:=r[1]+1;
     if not IsCyclic(S/U) then r[2]:=r[2]+1;fi;
    fi;
   od;
   for D in NormalSubgroups(M) do
    if Index(M,D)<>4 then continue;fi;
    if Size(Prod9(D,Z))=n then
     Assert(0,Intersection(D,Z)=Upper3(D));
     r[3]:=r[3]+1;
    fi;
    if not IsCyclic(M/D) then continue;fi;
    t:=First(GeneratorsOfGroup(M),x->not x^2 in D);
    for x in AsList(D) do
     if not ForAll(GeneratorsOfGroup(D),s->Comm(x,s) in U) then continue;fi;
     y:=Comm(x,t);
     if ForAll(GeneratorsOfGroup(DerivedSubgroup(M)),h->Comm(x,h)=One(M)) then
      Assert(0,ForAll(GeneratorsOfGroup(D),d->Comm(y,d)=One(M)));
      r[4]:=r[4]+1;
      if y<>One(M) then r[5]:=r[5]+1;fi;
     fi;
     if not t in Z or not ForAll(GeneratorsOfGroup(D),d->Comm(y,d)=One(M)) then continue;fi;
     for d in GeneratorsOfGroup(D) do
      h:=Comm(t,d);
      Assert(0,Comm(x,h)=One(M));
      Assert(0,ForAll(GeneratorsOfGroup(F9(M)),f->Comm(f,h)=One(M)));
      r[6]:=r[6]+1;
      if h<>One(M) then r[7]:=r[7]+1;fi;
      if not h in U then r[8]:=r[8]+1;fi;
     od;
    od;
   od;
  od;
 od;
 Print("kernels ",r,"\n");
 Print("class-four ",r4,"\n");
end;;

CheckPlanes9:=function()
 local n,i,P,N,M,D,Z,B,U,T,S,E,A,Y,t,b,c,g,H,L,J,R,q,v,r,z,e,d,w,l,bb,gg,a,eta,k;
 r:=List([1..8],i->0);
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   P:=SmallGroup(n,i);
   if IsAbelian(P) then continue;fi;
   R:=Centre(P);
   for M in NormalSubgroups(P) do
    if Index(P,M)<>4 or not IsCyclic(P/M) then continue;fi;
    U:=Centre(M);
    for N in NormalSubgroups(P) do
     if Index(P,N)<>4 or IsCyclic(P/N) or Size(Prod9(M,N))<>n then continue;fi;
     D:=Intersection(M,N);
     t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
     Z:=Intersection(Intersection(R,D),U);
     A:=Prod9(F9(M),Z);Y:=Prod9(F9(N),Z);
     for B in NormalSubgroups(P) do
      if not IsAbelian(B) or not IsSubgroup(M,B) or Size(Prod9(N,B))<>n then continue;fi;
      if Exponent(Intersection(B,U))>2 then continue;fi;
      T:=Intersection(B,D);
      S:=Prod9(Intersection(B,U),Prod9(F9(B),C9(B,M)));
      E:=Subgroup(P,Filtered(AsList(B),x->ForAll(GeneratorsOfGroup(M),d->Comm(x,d) in U)));
      bb:=Filtered(AsList(E),x->not x in T);
      if Length(bb)=0 then continue;fi;
      b:=bb[1];eta:=Comm(b,t);
      H:=ClosureGroup(N,b); L:=Prod9(F9(H),Z);
      Assert(0,IsSubgroup(ClosureGroup(Prod9(Y,U),eta),L));
      Assert(0,Prod9(A,Y)=Prod9(Y,Prod9(F9(B),C9(B,M))));
      r[1]:=r[1]+1;
      if eta<>One(P) then r[2]:=r[2]+1;fi;
      if Exponent(Intersection(U,B))<=2 and b^2 in U and ForAll(AsList(Intersection(U,B)),u->Comm(u,t^2)=One(P)) then
       for g in AsList(N) do
        Assert(0,(b*g)^8=g^8);r[3]:=r[3]+1;
       od;
      fi;
      if IsSubgroup(R,C9(Intersection(U,B),N)) and ForAll(GeneratorsOfGroup(D),d->Comm(eta,d) in R) and Comm(eta,t) in R then
       l:=LowerCentralSeriesOfGroup(H);k:=LowerCentralSeriesOfGroup(N);
       if Length(l)>4 then Assert(0,Length(k)>4 and l[4]=k[4]);else Assert(0,Length(k)<=4);fi;
       r[4]:=r[4]+1;
      fi;
      c:=First(AsList(B),x->not x in H);
      for g in [c,c*b] do
       J:=Prod9(F9(ClosureGroup(N,g)),Z);
       Assert(0,IsSubgroup(Prod9(J,U),A));
       Assert(0,Comm(g,t) in J);
       r[5]:=r[5]+1;
       if not Comm(g,t) in Prod9(A,Y) then r[6]:=r[6]+1;fi;
      od;
      if IsSubgroup(D,U) and IsSubgroup(R,C9(U,N)) and not IsSubgroup(Y,U) and Index(U,Intersection(U,Z))=2 then
       Assert(0,ForAll(GeneratorsOfGroup(D),d->Comm(eta,d) in Z));
       r[7]:=r[7]+1;
       if eta<>One(P) then r[8]:=r[8]+1;fi;
      fi;
     od;
    od;
   od;
  od;
 od;
 Print("planes ",r,"\n");
end;;
CheckAction9:=function()
 local v,r,h,w,d,B,T,X,j,a,b,c,f,g,q,l,S,R,Z,z,e,n,m,k,u;
 r:=[0,0,0];
 S:=GF(2);Z:=Zero(S);e:=One(S);
 T:=IdentityMat(3,S);T[3][2]:=e;
 for n in [2,3] do
  v:=AsList(S^n);w:=v[2];
  for X in Tuples(v,n) do
   B:=IdentityMat(n,S)+X;
   if B^4<>IdentityMat(n,S) or w*B<>w then continue;fi;
   l:=Set(List(v,d->d*X));
   if Length(l)>4 then continue;fi;
   for f in Tuples(AsList(S^3),n) do
    if w*f=Zero(w*f) or w*f*T<>w*f or ForAny(l,d->d*f*T<>d*f) then continue;fi;
    g:=B^-1*f*T-f;
    r[1]:=r[1]+1;
    if ForAll(l,d->d*g=Zero(d*g)) then continue;fi;
    r[2]:=r[2]+1;
    Assert(0,Length(l)=4 and Set(List(l,d->d*X))=Set([Zero(w),w]));
    q:=B^-1*g*T-g;
    Assert(0,Set(List(v,d->d*q))=Set([Zero(w*f),w*f]) and B^-1*q*T=q);
    if f*T<>f then r[3]:=r[3]+1;fi;
   od;
  od;
 od;
 Print("actions ",r,"\n");
end;;
CheckCentre9:=function()
 local m,i,G,H,Z,A,L,x,r;
 r:=[0,0,0];
 for m in [8,16,32,64] do
  for i in [1..NumberSmallGroups(m)] do
   G:=SmallGroup(m,i);
   if IsAbelian(G) then continue;fi;
   Z:=Centre(G);
   for H in MaximalSubgroups(G) do
    r[1]:=r[1]+1;
    if Index(H,Centre(H))<>Index(G,Z) then continue;fi;
    Assert(0,Prod9(H,Z)=G and DerivedSubgroup(G)=DerivedSubgroup(H));
    r[2]:=r[2]+1;
    for A in MaximalSubgroups(H) do
     if not IsNormal(G,A) then continue;fi;
     x:=First(GeneratorsOfGroup(H),x->not x in A);
     L:=Centralizer(A,x);
     if Index(L,Centre(L))=Index(A,Centre(A)) then
      Assert(0,Prod9(L,Centre(A))=A);
      if A<>L then r[3]:=r[3]+1;fi;
     fi;
    od;
   od;
  od;
 od;
 Print("centres ",r,"\n");
end;;
CheckKernels9();
CheckPlanes9();
CheckAction9();
CheckCentre9();
QUIT;
