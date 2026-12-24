SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Return the components of the index-two-intersection graph.
EM7comp:=function(L)
 local rem,ans,queue,A,nb;
 rem:=ShallowCopy(L); ans:=[];
 while Length(rem)>0 do
  queue:=[Remove(rem)];
  for A in queue do
   nb:=Filtered(rem,B->Index(A,Intersection(A,B))=2);
   Append(queue,nb); rem:=Difference(rem,nb);
  od;
  Add(ans,queue);
 od;
 return ans;
end;;

EM7graph:=function(G,c)
 local el,m,mx,D,T,K,ins,md,r,ad,out,w,A,Y,d,isC,h,cd,all,apart,cc;
 el:=Filtered(AllSubgroups(G),IsElementaryAbelian);
 m:=Maximum(List(el,Size)); mx:=Filtered(el,A->Size(A)=m);
 for D in NormalSubgroups(G) do
  if Index(G,D)<>4 then continue;fi;
  ins:=Filtered(el,A->IsSubgroup(D,A)); md:=Maximum(List(ins,Size));
  r:=m/md;
  if not r in [1,2] then continue;fi;
  ad:=Filtered(ins,A->Size(A)=md);
  out:=Difference(mx,ad);
  if Length(out)=0 then continue;fi;
  T:=Subgroup(D,Filtered(AsList(D),x->x^2=One(G)));
  K:=Omega(Centre(T),2,1);
  Assert(0,ForAll(ad,A->IsSubgroup(A,K)));
  isC:=IsCyclic(G/D);
  if not isC then
   w:=First(AsList(Centre(D)),x->Order(x)=2 and Centralizer(G,x)=D);
   if w=fail then continue;fi;
  fi;
  if r=1 then
   cd:=EM7comp(ad); all:=EM7comp(mx);
   apart:=Filtered(all,cc->Intersection(cc,ad)=[]);
   Assert(0,Length(all)<=Length(cd)+Length(apart));
   if not isC and ForAll(out,A->Index(A,Intersection(A,D))=4) then
    Assert(0,Length(all)=Length(cd)+Length(EM7comp(out))); c[1]:=c[1]+1;
   fi;
  else apart:=[out];fi;
  if isC then
   c[2]:=c[2]+1;
   for cc in apart do for A in cc do
    Y:=Intersection(A,D);
    Assert(0,not ForAny(ins,a->Size(a)>Size(Y) and IsSubgroup(a,Y)));
    Assert(0,IsSubgroup(Y,K) and IsSubgroup(Centralizer(G,K),A));
    if r=1 then Assert(0,md>=4*Size(K));fi;
    c[3]:=c[3]+1;
    if r=1 then c[4]:=c[4]+1;fi;
   od;od;
   for A in out do
    h:=First(AsList(A),x->not x in D);
    if not h in Centralizer(G,K) then
     Y:=Intersection(A,D);
     Assert(0,r=1 and Index(K,Intersection(K,Y))=2 and ClosureGroup(Y,K) in ad);
     Assert(0,Index(K,Centralizer(K,h))=2);
     c[5]:=c[5]+1;
    fi;
   od;
  else
   for A in out do
    Y:=Intersection(A,D); d:=Index(A,Y);
    Assert(0,not w in A and Size(ClosureGroup(Y,w))<=md);
    if d=2*r then
     Assert(0,ClosureGroup(Y,w) in ad);
     for h in Filtered(AsList(A),x->not x in D) do
      Assert(0,Set(AsList(K),x->Comm(x,h))=Set([One(G),Comm(w,h)]));
     od;
     c[6]:=c[6]+1;
    fi;
   od;
  fi;
  # An inclusion-maximal elementary subgroup in D contains w and
  # remains inclusion-maximal on the plane side.
  for A in ins do
   if ForAny(ins,a->Size(a)>Size(A) and IsSubgroup(a,A)) then continue;fi;
   if not isC then
    Assert(0,not ForAny(el,a->Size(a)>Size(A) and IsSubgroup(a,A)));
    c[7]:=c[7]+1;
   elif ForAny(el,a->Size(a)>Size(A) and IsSubgroup(a,A)) then
    Assert(0,ForAny(el,a->Index(a,Intersection(a,D))=2 and Intersection(a,D)=A));
    c[8]:=c[8]+1;
   fi;
  od;
 od;
end;;

EM7central:=function(G,c)
 local sub,B,C,I,E,Q,B1,P2,Q2,delta,g,CG,r,S,X,Y,Y0,om,ns,phi,p,m;
 sub:=Filtered(NormalSubgroups(G),A->Size(A)>1 and IsAbelian(A));
 for B in sub do for C in sub do
  if not IsSubgroup(Centralizer(G,B),C) then continue;fi;
  I:=Intersection(B,C);E:=ClosureGroup(B,C);Q:=Omega(E,2,1);
  B1:=Omega(B,2,1);
  P2:=Agemo(B,2,1);Q2:=Agemo(C,2,1);
  delta:=Index(Q2,Intersection(P2,Q2));
  Assert(0,Index(Q,B1)*delta=Index(C,I));
  Assert(0,Index(E,ClosureGroup(B,Q))=delta);
  c[1]:=c[1]+1;
  if Size(I)>1 and Index(Intersection(P2,Q2),Agemo(I,2,1))>1 then c[2]:=c[2]+1;fi;
  CG:=Centralizer(G,Q);
  for g in GeneratorsOfGroup(Intersection(CG,Centralizer(G,B))) do
   r:=Index(E,Centralizer(E,g)); Assert(0,r<=delta);
   if r>1 then c[3]:=c[3]+1;fi;
  od;
 od;od;
 # Test the displacement counting identity with isomorphic normal copies.
 ns:=NormalSubgroups(G);
 for X in ns do for Y in ns do
  if X=Y or Size(X)<>Size(Y) then continue;fi;
  phi:=IsomorphismGroups(X,Y); if phi=fail then continue;fi;
  S:=Intersection(X,Y); Y0:=PreImage(phi,S);
  om:=K->Length(Filtered(AsList(K),g->g^2=One(G)));
  Assert(0,om(X)-om(Y0)=om(Y)-om(S));
  if om(X)>om(Y0) then c[4]:=c[4]+1;fi;
  if IsAbelian(X) then continue;fi;
  B:=Centre(X);C:=Centre(Y);
  m:=Size(X)*Size(B);
  if Centralizer(G,X)<>B or Centralizer(G,Y)<>C or
     Size(S)*Size(Centralizer(G,S))<>m or Size(ClosureGroup(X,Y))*Size(Intersection(B,C))<>m then continue;fi;
  p:=Index(B,Intersection(B,Y));r:=Index(X,S);
  if p<>Index(C,Intersection(C,X)) then continue;fi;
  Assert(0,Index(S,Centre(S))*(r/p)^2=Index(X,B));
  c[5]:=c[5]+1;
  if p=r then
   Assert(0,DerivedSubgroup(X)=DerivedSubgroup(Y));c[6]:=c[6]+1;
  fi;
 od;od;
end;;

EM7test:=function()
 local i,n,G,c,d;
 c:=[0,0,0,0,0,0,0,0]; d:=[0,0,0,0,0,0];
 for n in [8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
   if n=64 and i mod 7<>0 then continue;fi;
   G:=SmallGroup(n,i);
   EM7graph(G,c);
   if n<=32 and not IsAbelian(G) then EM7central(G,d);fi;
  od;
 od;
 Print("graph: plane-only, cyclic, detached incl double, detached equal, moving, M-replacements, preserved, lost: ",c,"\n");
 Print("bottom square identities, extra mixed roots, moving elements, displacements, overlap, saturated: ",d,"\n");
end;;
EM7test();

# Sharp graph controls. A plane of shears on U=F2^4 with common fixed
# plane K; every nonzero shear has rank two. Enumerate elementary
# subgroups by adjoining commuting involutions, not all subgroups of N.
EM7explicit:=function()
 local pts,perm,U,K,b,h,t,G,D,N,A,gens,z,find,mx,T,ad;
 pts:=Tuples([0,1],4);
 perm:=f->PermList(List(pts,x->Position(pts,f(x) mod 2)));
 gens:=List(IdentityMat(4),y->perm(x->x+y));
 U:=Group(gens);K:=Group(gens{[1,2]});
 b:=perm(x->x+[x[3],x[4],0,0]);
 h:=perm(x->x+[x[4],x[3]+x[4],0,0]);
 G:=Group(Concatenation(gens,[b,h]));
 Assert(0,Size(G)=64 and Centralizer(G,gens[3])=U);
 EM7graph(G, [0,0,0,0,0,0,0,0]);
 t:=(17,18,19,20,21,22,23,24); z:=t^4;
 N:=ClosureGroup(G,t);
 D:=Group(Concatenation(gens,[b,h*t^2]));
 Assert(0,Size(N)=512 and IsNormal(N,D) and Index(N,D)=4 and IsCyclic(N/D));
 find:=function(Y)
  local a,inv,cl,mx;
  inv:=Filtered(AsList(Y),a->Order(a)=2);
  cl:=[TrivialSubgroup(Y)];
  while true do
   mx:=Set(Concatenation(List(cl,A->List(Filtered(inv,x->not x in A and
                 ForAll(GeneratorsOfGroup(A),a->Comm(a,x)=One(Y))),x->ClosureGroup(A,x)))));
   if Length(mx)=0 then return cl;fi;
   cl:=mx;
  od;
 end;
 mx:=find(G); Assert(0,Length(mx)=2 and U in mx and Length(EM7comp(mx))=2);
 Assert(0,ForAll(Difference(mx,[U]),A->Index(A,Intersection(A,U))=4));
 ad:=find(D);mx:=find(N);
 Assert(0,Length(ad)=1 and Length(mx)=2 and Length(EM7comp(mx))=2 and Size(ad[1])=32);
 A:=First(mx,Y->not Y in ad); T:=Intersection(A,D);
 Assert(0,Size(T)=16 and T=Group(Concatenation(gens{[1,2]},[b,z])));
 Assert(0,ForAll(AsList(Centralizer(D,T)),x->Order(x)<>2 or x in T));
 Assert(0,Size(ad[1])=4*Size(Centre(Subgroup(D,Filtered(AsList(D),x->x^2=One(D))))));
 Print("sharp controls: M64 plane-only, N512 equal detached, trace size ",Size(T),"\n");
end;;
EM7explicit();

# Additive C4^2, action by matrices (right convention), all parity-stable
# C4 characters. Test the inversion/double-difference criterion.
EM7norm:=function()
 local T,M,v,beta,a,c,r,n;
 T:=Tuples([0..3],2);n:=[0,0,0];
 for a in T do for c in T do
  M:=[a,c];
  if DeterminantMat(M) mod 2=0 or (M^4 mod 4)<>IdentityMat(2) then continue;fi;
  r:=M-IdentityMat(2);
  for beta in T do
   if beta mod 2=[0,0] or (r*beta) mod 2<>[0,0] then continue;fi;
   n[1]:=n[1]+1;
   for v in T do
    if (v*M^2+v) mod 4<>[0,0] or (v*beta) mod 2=0 then continue;fi;
    Assert(0,((v*r^2)*beta) mod 4=2);
    Assert(0,(v*r) mod 2<>[0,0]);
    n[2]:=n[2]+1;
    if (M^2 mod 4)<>IdentityMat(2) then n[3]:=n[3]+1;fi;
   od;
  od;
 od;od;
 Print("parity-invariant pairs, inverted odd vectors, order-four actions: ",n,"\n");
end;;
EM7norm();

# At a=4 a complement with three isomorphic overgroups forces elementary H/X.
EM7plane:=function()
 local i,G,F,S,K,n;
 n:=[0,0];
 for i in [1..NrSmallGroups(16)] do
  G:=SmallGroup(16,i);S:=Filtered(AllSubgroups(G),A->Size(A)=4 and IsElementaryAbelian(A));
  for F in S do
   if not IsNormal(G,F) or not ForAny(S,K->Size(Intersection(F,K))=1) then continue;fi;
   n[1]:=n[1]+1;
   if Length(Set(Filtered(MaximalSubgroups(G),K->IsSubgroup(K,F)),IsAbelian))=1 then
    Assert(0,IsElementaryAbelian(G));n[2]:=n[2]+1;
   fi;
  od;
 od;
 Print("plane complements, uniform lines: ",n,"\n");
end;;
EM7plane();

# Weight replacement where X and its centralizer E attain the ambient
# CD maximum. Check arbitrary admissible subgroups and exact equalities
# for every exponent-bounded maximizer.
EM7weight:=function()
 local n,i,G,ss,wt,ab,m,X,E,V,S,A,A0,C,q,B,em,mx,c,u,Az,idx;
 c:=[0,0,0,0,0];
 for n in [8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
   if n=64 and i mod 37<>0 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   ss:=AllSubgroups(G);
   wt:=Y->Size(Y)*Size(Centralizer(G,Y));m:=Maximum(List(ss,wt));
   ab:=Filtered(ss,IsAbelian);
   for X in Filtered(ss,Y->IsNormal(G,Y) and wt(Y)=m and IsSubgroup(Y,Centralizer(G,Y))) do
    E:=Centralizer(G,X);
    for q in Set(ab,Exponent) do
     if q<Exponent(E) then continue;fi;
     S:=Filtered(ab,Y->Exponent(Y)<=q);
     mx:=Maximum(List(S,Size));c[1]:=c[1]+1;
     Assert(0,Maximum(List(Filtered(S,Y->IsSubgroup(X,Y)),Size))=mx);
     for A in S do
      A0:=Intersection(A,X);C:=Centralizer(E,A);
      B:=ClosureGroup(E,A0);
      Assert(0,B in S and Size(B)>=Size(A) and Index(E,C)>=Index(A,A0));
      c[2]:=c[2]+1;
      if Size(A)=mx then
       Assert(0,Size(B)=mx and Intersection(E,A)=C and wt(ClosureGroup(A,X))=m);
       c[3]:=c[3]+1;
       if not IsSubgroup(X,A) then c[4]:=c[4]+1;fi;
      fi;
     od;
    od;
   od;
   # Index-two replacement by a moving central involution, preserving exponent.
   for X in MaximalSubgroups(G) do
    u:=First(AsList(Centre(X)),v->Order(v)=2 and not v in Centre(G));
    if u=fail then continue;fi;
    for A in Filtered(ab,A->not IsSubgroup(X,A)) do
     Az:=ClosureGroup(Intersection(A,X),u);
     Assert(0,IsAbelian(Az) and Size(Az)=Size(A) and Exponent(Az)<=Exponent(A)
               and Index(A,Intersection(A,Az))=2);c[5]:=c[5]+1;
    od;
   od;
  od;
 od;
 Print("CD/exponent settings, replacements, maxima, exterior maxima, parity repairs: ",c,"\n");
end;;
EM7weight();
QUIT;
