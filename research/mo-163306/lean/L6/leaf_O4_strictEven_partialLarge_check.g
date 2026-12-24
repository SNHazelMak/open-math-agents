SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
PL6F:=FrattiniSubgroup;;
PL6K:=G->PL6F(PL6F(G));;
PL6Comm:=CommutatorSubgroup;;
PL6Om:=B->Subgroup(B,Filtered(AsList(B),x->x^2=One(B)));;
PL6cyc:=function()
 local n,i,M,B,H,U,S,E,r,b,g,d,m,L,cnt;
 cnt:=[0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   M:=SmallGroup(n,i);
   if IsAbelian(M) then continue; fi;
   for B in NormalSubgroups(M) do
    if Size(B)<8 or not IsAbelian(B) then continue; fi;
    U:=Intersection(B,Centre(M));
    if Exponent(U)>2 then continue; fi;
    S:=ClosureGroup(U,ClosureGroup(PL6F(B),PL6Comm(B,M)));
    if Index(S,U)<2 or not IsCyclic(S/U) then continue; fi;
    H:=Centralizer(M,B);
    if ForAny(RightTransversal(M,H),g->not g in H and Index(B,Centralizer(B,g))<4) then continue; fi;
    if IsSubgroup(U,PL6Comm(B,M)) then continue; fi;
    m:=LogInt(Index(S,U),2);
    cnt[Minimum(m,3)]:=cnt[Minimum(m,3)]+1;
    b:=First(AsList(B),x->ClosureGroup(U,x^2)=S);
    Assert(0,b<>fail);
    r:=b^2;
    Assert(0,Order(r)=2^(m+1) and PL6Om(S)=U);
    Assert(0,IsSubgroup(H,PL6F(M)));
    E:=Subgroup(B,Filtered(AsList(B),x->x^2 in U));
    Assert(0,ClosureGroup(E,b)=B);
    Assert(0,IsSubgroup(U,PL6Comm(E,M)));
    Assert(0,PL6K(B)=Group(r^2));
    if m>=2 then
     for d in B do
      if Order(d)>=8 then
       Assert(0,r^(2^m) in Group(d));
       cnt[4]:=cnt[4]+1;
      fi;
     od;
    fi;
    for g in RightTransversal(M,H) do
     if Comm(r,g)<>One(B) then
      Assert(0,Group(Comm(r,g))=Group(r^2));
     fi;
    od;
   od;
  od;
 od;
 Print("cyclic [m=1,m=2,m>=3,long elements] ",cnt,"\n");
end;;

# One-line tests. No assumption on whether the other lines match.
PL6line:=function()
 local n,i,G,B,N,b,K,T,U,Q,X,A,E,cnt,D,t,S,d,L,H,J,R;
 cnt:=[0,0,0,0,0,0];
 for n in [16,32] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue; fi;
   for N in MaximalSubgroups(G) do
    K:=PL6K(N);
    for B in NormalSubgroups(G) do
     if IsSubgroup(N,B) or not IsAbelian(B) then continue; fi;
     T:=Intersection(B,N);
     b:=First(AsList(B),x->not x in N);
     Q:=ClosureGroup(PL6F(B),PL6Comm(B,N));
     Assert(0,PL6F(G)=ClosureGroup(PL6F(N),Q));
     X:=ClosureGroup(K,ClosureGroup(PL6F(Q),PL6Comm(Q,PL6F(N))));
     Assert(0,PL6K(G)=X);
     cnt[1]:=cnt[1]+1;
     if IsSubgroup(Centralizer(G,B),K) and IsSubgroup(ClosureGroup(K,PL6Om(B)),X) then
      Assert(0,PL6F(X)=PL6F(K));
      cnt[2]:=cnt[2]+1;
      if X<>K then cnt[3]:=cnt[3]+1;fi;
     fi;
     for D in MaximalSubgroups(N) do
      if not IsNormal(G,D) or not IsSubgroup(D,T) then continue;fi;
      t:=First(AsList(N),x->not x in D);
      S:=ClosureGroup(PL6F(B),PL6Comm(B,D));
      if not t^2 in Centralizer(G,S) then continue;fi;
      if not IsSubgroup(Centralizer(G,B),PL6Comm(Group(t^2),D)) then continue;fi;
      H:=PL6Comm(B,Group(t^2));
      Assert(0,IsSubgroup(Centralizer(G,D),H));
      cnt[4]:=cnt[4]+1;
      if Size(H)>1 then cnt[5]:=cnt[5]+1;fi;
      if not IsSubgroup(Centre(G),H) then continue;fi;
      d:=Comm(b,t);
      Assert(0,Comm(d,t^2)=One(G));
      cnt[6]:=cnt[6]+1;
     od;
    od;
   od;
  od;
 od;
 Print("line [formula,third,strict,t^2 fixed,nontrivial,d fixed] ",cnt,"\n");
end;;
PL6eng:=function()
 local stats,n,i,G,N,K,B,b,d,t,g,h,Z,X,U,R,sq,rankok,engel,gg;
 stats:=[0,0,0,0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 7<>1 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) or NilpotencyClassOfGroup(G)>3 or Exponent(Centre(G))>2 then continue;fi;
   gg:=GeneratorsOfGroup(G);
   sq:=function(x,y) return Comm(x,y)^2; end;
   rankok:=x->Size(Subgroup(G,List(gg,g->sq(x,g))))<=2;
   engel:=x->ForAll(gg,g->Comm(x^2,g)=sq(x,g));
   for d in AsList(G) do
    for g in gg do
     for h in gg do
      Assert(0,sq(d,g*h)=sq(d,g)*sq(d,h));
      stats[1]:=stats[1]+1;
     od;
    od;
    if engel(d) then
     Assert(0,ForAll(AsList(G),g->Comm(d^2,g)=sq(d,g)));
     stats[2]:=stats[2]+1;
    fi;
   od;
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) then continue;fi;
    N:=First(MaximalSubgroups(G),N->not IsSubgroup(N,B));
    if N=fail then continue;fi;
    K:=PL6F(DerivedSubgroup(N));
    b:=First(AsList(B),x->not x in N);
    Assert(0,engel(b));
    for d in AsList(N) do
     X:=b*d;
     Assert(0,Comm(X^2,b)=Comm(d^2,b) and sq(X,b)=sq(d,b));
     stats[3]:=stats[3]+1;
     if Comm(Comm(b,d),d^2)=One(G) and Comm(b^2,d^2)=One(G) then
      Assert(0,X^4=b^4*d^4*sq(b,d));
      stats[4]:=stats[4]+1;
     fi;
     if sq(d,b)<>Comm(d^2,b) then
      Assert(0,not engel(d) and not engel(X));
      stats[5]:=stats[5]+1;
     fi;
     if engel(X) and rankok(X) and ForAny(gg,t->not sq(X,t) in K) then
      for g in GeneratorsOfGroup(N) do
       if sq(b,g) in K then
        Assert(0,Comm(X^2,g)=One(G));
        stats[6]:=stats[6]+1;
       fi;
      od;
     fi;
     if engel(d) and rankok(d) and not sq(d,b) in K then
      Assert(0,d^2 in Centre(N));
      stats[7]:=stats[7]+1;
     fi;
     if d^4=One(G) and engel(d) and rankok(d) then stats[8]:=stats[8]+1;fi;
    od;
   od;
  od;
 od;
 Print("Engel [biadditive,extension,coset,quartic,exclusions,exterior cut,inside cut,counted] ",stats,"\n");
end;;
PL6quartic:=function()
 local n,i,G,d,t,g,h,N,D,M,B,K,E,Y,Q,L,Z,X,b,stats,p,q,nu;
 stats:=[0,0,0,0,0,0,0];
 nu:=A->Number(AsList(A),x->x^4=One(A));
 for n in [8,16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if NilpotencyClassOfGroup(G)>3 or Exponent(Centre(G))>2 then continue;fi;
   for g in GeneratorsOfGroup(G) do
    for h in AsList(G) do
     Assert(0,(g*h)^4=g^4*h^4*Comm(g,h)^2);
     stats[1]:=stats[1]+1;
    od;
   od;
   Assert(0,IsAbelian(PL6F(G)) and IsSubgroup(Centre(G),PL6K(G)));
   for E in MaximalSubgroups(G) do
    for D in MaximalSubgroups(E) do
     if not IsNormal(G,D) or not IsCyclic(G/D) then continue;fi;
     t:=First(AsList(G),x->not x in E);
     K:=PL6K(D);
     L:=ClosureGroup(K,PL6F(DerivedSubgroup(G)));
     Assert(0,PL6K(G)=ClosureGroup(L,t^4));
     Assert(0,nu(E)=2*nu(D));
     stats[2]:=stats[2]+1;
     if not t^4 in L then
      Assert(0,nu(G)=2*nu(D));
      stats[3]:=stats[3]+1;
     fi;
    od;
   od;
   if n=64 and i mod 8<>1 then continue;fi;
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) then continue;fi;
    for D in MaximalSubgroups(G) do
     if IsSubgroup(D,B) then continue;fi;
     b:=First(AsList(B),x->not x in D);
     if not b^2 in Centre(G) then continue;fi;
     Assert(0,nu(G)=2*nu(D));
     stats[4]:=stats[4]+1;
    od;
   od;
  od;
 od;
 # Independent cyclic & plane control, allowing a nonelementary centre.
 G:=AbelianGroup([8,2,2]);t:=G.1;B:=Group(G.2,G.3);D:=Group(t^4);
 N:=Group(t);M:=ClosureGroup(B,D);
 Assert(0,PL6K(N)<>PL6K(D) and nu(N)=2*nu(D) and nu(M)>nu(N));
 stats[5]:=nu(N);stats[6]:=nu(M);
 # Non-vacuous inside Engel test: shear by an element of order four.
 X:=Cartesian([0..3],[0..3]);
 p:=f->PermList(List(X,x->Position(X,List(f(x),a->a mod 4))));
 b:=p(x->x+[1,0]);d:=p(x->x+[0,1]);t:=p(x->[x[1],x[2]+x[1]]);
 G:=Group(b,t,d);N:=Group(t,d,b^2);
 Assert(0,Index(G,N)=2 and IsNormal(G,Group(b,d)) and t^2 in Centre(N));
 Assert(0,Comm(t,b)^2=d^2 and not d^2 in PL6F(DerivedSubgroup(N)));
 Assert(0,ForAll(AsList(G),g->Comm(t^2,g)=Comm(t,g)^2 and Comm(t,g)^2 in Group(d^2)));
 stats[7]:=Size(G);
 Print("quartic [identity,cyclic markings,strict,central square,control N,M,shear G] ",stats,"\n");
end;;
PL6length:=function()
 local n,i,P,B,C,U,S,Z,E,T,Y,F,N,D,L,Q,d,c,t,a,b,x,k,j,V,H,delta,cnt,check;
 cnt:=[0,0,0,0,0];
 delta:=function(B,N,k) local i;for i in [1..k] do B:=PL6Comm(B,N);od;return B;end;
 check:=function(P,B,C,D,N,U)
  local S,Z,E,Y,Q,k,J,H,a;
  S:=ClosureGroup(U,ClosureGroup(PL6F(B),PL6Comm(B,D)));
  Z:=PL6Comm(C,N);
  Y:=PL6Comm(B,C);
  Assert(0,IsSubgroup(ClosureGroup(S,Y),delta(B,N,2)));
  Assert(0,IsSubgroup(ClosureGroup(PL6Comm(S,N),Z),delta(B,N,3)));
  cnt[1]:=cnt[1]+1;
  if not IsSubgroup(S,delta(B,N,2)) then cnt[2]:=cnt[2]+1;fi;
  if Size(delta(B,N,3))>1 then cnt[3]:=cnt[3]+1;fi;
  E:=Subgroup(B,Filtered(AsList(B),x->x^2 in U and ForAll(GeneratorsOfGroup(D),d->Comm(x,d) in U)));
  Q:=PL6Comm(E,C);
  Assert(0,IsSubgroup(ClosureGroup(U,Q),delta(E,N,2)));
  Assert(0,IsSubgroup(U,delta(Q,N,2)));
  Assert(0,IsSubgroup(U,delta(E,N,4)));
  Assert(0,Size(delta(E,N,6))=1);
  if not IsSubgroup(N,E) then cnt[4]:=cnt[4]+1;fi;
  for a in GeneratorsOfGroup(E) do
   H:=NormalClosure(P,Group(a));
   J:=ClosureGroup(N,a);
   for k in [2..5] do
    Assert(0,delta(J,J,k-1)=ClosureGroup(delta(N,N,k-1),delta(H,N,k-1)));
    cnt[5]:=cnt[5]+1;
   od;
  od;
 end;
 for n in [16] do
  for i in [1..NumberSmallGroups(n)] do
   P:=SmallGroup(n,i);
   if IsAbelian(P) then continue;fi;
   L:=Filtered(NormalSubgroups(P),IsAbelian);
   for N in MaximalSubgroups(P) do
    for D in MaximalSubgroups(N) do
     if not IsNormal(P,D) then continue;fi;
     for B in L do
      if IsSubgroup(N,B) or not IsSubgroup(D,PL6Comm(P,B)) or not IsSubgroup(D,PL6F(B)) then continue;fi;
      C:=First(L,c->IsSubgroup(N,c) and not IsSubgroup(D,c));
      if C=fail then continue;fi;
      U:=PL6Om(Intersection(B,Centre(P)));
      check(P,B,C,D,N,U);
     od;
    od;
   od;
  od;
 od;
 # A length-four unipotent module, with a nonzero contribution from [B,C].
 V:=Tuples([0,1],4);
 a:=x->PermList(List(V,v->Position(V,List(v+x,j->j mod 2))));
 B:=Group(List(IdentityMat(4),a));
 t:=PermList(List(V,v->Position(V,List([v[1],v[2]+v[1],v[3]+v[2],v[4]+v[3]],j->j mod 2))));
 P:=ClosureGroup(B,t);D:=PL6Comm(B,P);N:=ClosureGroup(D,t);
 C:=ClosureGroup(delta(B,N,2),t^2);U:=TrivialSubgroup(B);
 Assert(0,IsAbelian(C) and IsNormal(P,C) and Index(N,D)=4 and Size(delta(B,N,3))=2);
 check(P,B,C,D,N,U);
 Print("length [cases,Y needed,third nonzero,exterior,adjoin] ",cnt,"\n");
end;;
PL6norm:=function()
 local ell,h,G,B,p,u,a,r,g,x,b,n,j,l,cnt,delta,T,K,X;
 cnt:=[0,0,0,0];
 for ell in [2..15] do
  if ell=2 then h:=3;else h:=Maximum(4,ell);fi;
  for j in [1..ell+4] do
   if j>=5 then
    Assert(0,h-LogInt(Gcd(2^h,j),2)+j-1>=ell+4);
    cnt[1]:=cnt[1]+1;
   fi;
  od;
  for p in Partitions(ell) do
   if Length(p)<2 or ell=2 then continue;fi;
   Assert(0,Sum(p,i->Maximum(0,i-h+4))<=4);
   Assert(0,p[1]+2-h+2<=3);
   cnt[2]:=cnt[2]+1;
  od;
 od;
 # Small-group check of the filtered norm implication with h=4.
 delta:=function(B,G) return ClosureGroup(PL6F(B),PL6Comm(B,G));end;
 for n in [16,32,64] do
  for j in [1..NumberSmallGroups(n)] do
   if n=64 and j mod 9<>1 then continue;fi;
   G:=SmallGroup(n,j);
   if IsAbelian(G) then continue;fi;
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) or Size(B)<4 or Exponent(B)>8 then continue;fi;
    X:=B;
    for r in [1..6] do X:=delta(X,G);od;
    if Size(X)>1 then continue;fi;
    K:=B;
    for r in [1..3] do K:=PL6Comm(K,G);od;
    if Exponent(K)>4 then continue;fi;
    for g in RightTransversal(G,B) do
     for b in GeneratorsOfGroup(B) do
      Assert(0,(b*g)^16=g^16);
      cnt[3]:=cnt[3]+1;
     od;
    od;
   od;
  od;
 od;
 # A non-central order-16 subgroup with nontrivial action on its order-4 layer.
 G:=DihedralGroup(IsPcGroup,32);
 B:=First(MaximalSubgroups(G),IsCyclic);
 for g in AsList(G) do
  for b in GeneratorsOfGroup(B) do
   Assert(0,(b*g)^16=g^16);
   cnt[4]:=cnt[4]+1;
  od;
 od;
 Print("norm [valuations,partitions,small-group tests,dihedral] ",cnt,"\n");
end;;
PL6short:=function()
 local n,i,G,B,Y,F,W,V,U,S,X,L,J,g,b,A,E,T,cnt,del;
 cnt:=[0,0,0,0];
 del:=function(X,G) return ClosureGroup(PL6F(X),PL6Comm(X,G));end;
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 7<>0 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   for B in NormalSubgroups(G) do
    if Size(B)<4 or not IsAbelian(B) then continue;fi;
    W:=PL6F(B);
    if Size(W)<=16 and Exponent(W)<=8 then
     V:=First(Concatenation([W],MaximalSubgroups(W)),X->IsNormal(G,X) and Size(X)<=8
         and Exponent(X)<=4 and IsSubgroup(Centre(G),PL6F(X)));
     Assert(0,V<>fail);
     cnt[1]:=cnt[1]+1;
    fi;
    if Exponent(B)>8 then continue;fi;
    S:=del(B,G);
    U:=PL6Om(Intersection(S,Centre(G)));
    if Index(S,U)<>4 or not IsElementaryAbelian(S/U) then continue;fi;
    E:=Filtered(AsList(B),b->ForAll(AsList(G),g->(b*g)^8=g^8));
    Assert(0,Length(E)*2>=Size(B));
    cnt[2]:=cnt[2]+1;
    if not IsSubgroup(U,PL6Comm(S,G)) then cnt[3]:=cnt[3]+1;fi;
   od;
  od;
 od;
 # A transvection on the plane and another nontrivial action on U.
 G:=AbelianGroup([4,4,4,2,2]);
 A:=GeneratorsOfGroup(G);
 for b in [0,1] do
  X:=[A[1]*A[2],A[2]*A[4]^b,A[3],A[4]*A[5],A[5]];
  L:=GroupHomomorphismByImages(G,G,A,X);
  Assert(0,IsBijective(L));
  for g in AsList(G) do
   Assert(0,Product([0..7],j->Image(L^j,g))=One(G));
   cnt[4]:=cnt[4]+1;
  od;
 od;
 Print("short [small subgroups,planes,moving,automorphism controls] ",cnt,"\n");
end;;
PL6all:=function()
 local n,i,G,N,B,V,b,L,Q,g,d,t,x,J,r,cnt,h,E,K,F,Y,check;
 cnt:=[0,0,0,0,0,0];
 check:=function(G,N,V,B,b,t)
  local L,Q,g,d,x,J,r,K,F,Jb,H;
  Jb:=Subgroup(B,List(AsList(N),g->Comm(b,g)));
  L:=ClosureGroup(PL6F(DerivedSubgroup(N)),PL6Comm(Jb,DerivedSubgroup(N)));
  Q:=ClosureGroup(L,NormalClosure(N,Subgroup(B,List(AsList(V),g->Comm(b^2,g)))));
  Assert(0,PL6F(DerivedSubgroup(G))=ClosureGroup(L,PL6F(Jb)));
  r:=Comm(b^2,t);
  cnt[1]:=cnt[1]+1;
  if not r in Q then cnt[2]:=cnt[2]+1;fi;
  for d in AsList(N) do
   x:=b*d;
   for g in GeneratorsOfGroup(N) do
    Assert(0,Comm(x,g)^2*(Comm(b^2,g)^d)^-1 in L);
    cnt[3]:=cnt[3]+1;
   od;
   if not r in Q then
    if not d in V then
     Assert(0,not Comm(d,b)^2 in Q);
     cnt[4]:=cnt[4]+1;
    fi;
    H:=Subgroup(G,List(AsList(G),g->Comm(x,g)^2));
    if Size(H)<=2 and ForAll(AsList(G),g->Comm(x^2,g)=Comm(x,g)^2) then
     Assert(0,IsSubgroup(Centralizer(G,x^2),V));
     cnt[5]:=cnt[5]+1;
    fi;
   fi;
   if Size(PL6Comm(Jb,DerivedSubgroup(N)))>1 then cnt[6]:=cnt[6]+1;fi;
  od;
 end;
 for n in [16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if (n=64 and i mod 7<>1) or (n=128 and i mod 103<>1) then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) or Exponent(B)<4 then continue;fi;
    N:=First(MaximalSubgroups(G),N->not IsSubgroup(N,B));
    if N=fail then continue;fi;
    V:=First(MaximalSubgroups(N),V->IsNormal(G,V));
    b:=First(AsList(B),x->not x in N);
    t:=First(AsList(N),x->not x in V);
    check(G,N,V,B,b,t);
   od;
  od;
 od;
 # Keep r outside Q: cyclic rotation b and a reflection t.
 G:=DihedralGroup(IsPcGroup,32);
 B:=First(MaximalSubgroups(G),IsCyclic);
 N:=First(MaximalSubgroups(G),N->N<>B);
 V:=Intersection(N,B);
 check(G,N,V,B,First(AsList(B),x->not x in N),First(AsList(N),x->not x in V));
 Print("all-class [markings,separated,product,odd,Engel,noncommuting] ",cnt,"\n");
end;;
PL6even:=function()
 local n,i,G,C,N,D,V,Q,Z,t,c,B,M,X,H,stats,K,b,R,Y;
 stats:=[0,0,0,0,0,0,0];
 for n in [16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if n=128 and i mod 67<>0 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) or NilpotencyClassOfGroup(G)>3 or Exponent(Centre(G))>2 then continue;fi;
   B:=Filtered(NormalSubgroups(G),IsAbelian);
   for V in MaximalSubgroups(G) do
    for D in MaximalSubgroups(V) do
     if not IsNormal(G,D) or not IsCyclic(G/D) then continue;fi;
     for C in B do
      if not IsSubgroup(V,C) then continue;fi;
      Q:=PL6F(C);
      if Exponent(DerivedSubgroup(D))<=2 then
       Assert(0,IsSubgroup(Centre(D),Q));
       stats[1]:=stats[1]+1;
      fi;
      if not IsSubgroup(Centre(D),Q) then continue;fi;
      Assert(0,IsSubgroup(Centralizer(G,Q),V));
      Z:=PL6Comm(Q,G);
      Assert(0,IsSubgroup(PL6F(DerivedSubgroup(G)),Z));
      stats[2]:=stats[2]+1;
      if Size(Z)>1 then stats[3]:=stats[3]+1;fi;
     od;
    od;
   od;
   for C in B do
    Q:=PL6F(C);H:=Centralizer(G,Q);
    if Index(G,H)>2 or Size(PL6Comm(Q,G))>2 then continue;fi;
    X:=Subgroup(C,Filtered(AsList(C),x->x^2 in Centre(G)));
    Assert(0,Index(C,X)<=2);
    stats[4]:=stats[4]+1;
    if Index(C,X)=2 then stats[5]:=stats[5]+1;fi;
    N:=First(MaximalSubgroups(G),N->not IsSubgroup(N,C));
    if N=fail then continue;fi;
    b:=First(AsList(C),x->not x in N);
    Y:=PL6F(DerivedSubgroup(N));
    Assert(0,PL6F(DerivedSubgroup(G))=ClosureGroup(Y,PL6Comm(Group(b^2),N)));
    stats[6]:=stats[6]+1;
    if Exponent(DerivedSubgroup(G))<=2 then
     Assert(0,PL6K(G)=ClosureGroup(PL6K(N),b^4));
     stats[7]:=stats[7]+1;
    fi;
   od;
  od;
 od;
 Print("even [elementary D',central C^2,moving,rank,strict,line formula,fourth] ",stats,"\n");
end;;
PL6lift:=function()
 local n,i,G,N,B,b,V,U,d,g,t,H,R,q,J,L,Z,X,E,Y,cnt;
 cnt:=[0,0,0,0,0,0];
 q:=function(x,g) return Comm(x,g)^2;end;
 for n in [16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if (n=64 and i mod 5<>1) or (n=128 and i mod 79<>1) then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) then continue;fi;
    N:=First(MaximalSubgroups(G),N->not IsSubgroup(N,B));
    if N=fail then continue;fi;
    b:=First(AsList(B),x->not x in N);
    for V in MaximalSubgroups(N) do
     if not IsNormal(G,V) or not b^2 in V then continue;fi;
     U:=PL6Om(Intersection(B,Centre(V)));
     if not b^2 in U or not ForAll(GeneratorsOfGroup(V),d->Comm(b,d) in U) then continue;fi;
     t:=First(AsList(N),x->not x in V);
     Z:=PL6Comm(U,N);
     if Size(Z)>2 then continue;fi;
     J:=Subgroup(B,List(AsList(N),g->Comm(b,g)));
     Assert(0,IsSubgroup(U,PL6Comm(J,N)));
     Assert(0,IsSubgroup(Z,PL6Comm(J,DerivedSubgroup(N))));
     Y:=PL6F(DerivedSubgroup(N));L:=PL6F(DerivedSubgroup(G));
     Assert(0,IsSubgroup(ClosureGroup(Y,Z),L));
     cnt[1]:=cnt[1]+1;
     if L<>Y then cnt[2]:=cnt[2]+1;fi;
     if Size(PL6Comm(J,N))>1 then cnt[3]:=cnt[3]+1;fi;
     for d in AsList(V) do
      Assert(0,Comm(d^2,b)=One(G) and q(d,b)=One(G));
      for g in AsList(N) do
       Assert(0,q(d,g*b)=q(d,g) and Comm(d^2,g*b)=Comm(d^2,g));
       cnt[4]:=cnt[4]+1;
       if q(d,g)<>One(G) then cnt[5]:=cnt[5]+1;fi;
      od;
      if ForAll(AsList(N),g->Comm(d^2,g)=q(d,g)) then
       Assert(0,ForAll(AsList(G),g->Comm(d^2,g)=q(d,g)));
       cnt[6]:=cnt[6]+1;
      fi;
     od;
    od;
   od;
  od;
 od;
 Print("lift [markings,strict,mixed,extensions,nontrivial,Engel] ",cnt,"\n");
end;;
PL6align:=function()
 local W,V,L,X,Y,K,H,T,U,z,r,G,F,E,a,cnt;
 W:=ElementaryAbelianGroup(8);
 V:=NormalSubgroups(W);
 L:=Filtered(V,v->Size(v)=2);
 cnt:=[0,0,0,0];
 for X in V do
  for Y in V do
   if Size(X)<>Size(Y) or X=Y then continue;fi;
   for H in V do
    if not IsSubgroup(X,H) or IsSubgroup(Y,H) or ClosureGroup(Y,H)<>ClosureGroup(X,Y) then continue;fi;
    for z in AsList(W) do
     G:=ClosureGroup(Y,z);
     for r in AsList(W) do
      T:=ClosureGroup(ClosureGroup(Y,H),r);
      U:=ClosureGroup(ClosureGroup(Y,H),r*z);
      cnt[1]:=cnt[1]+1;
      if Size(G)<>Size(T) or Size(G)<>Size(U) then continue;fi;
      Assert(0,G=T and G=U and G=ClosureGroup(X,Y) and Index(G,Y)=2);
      cnt[2]:=cnt[2]+1;
      for K in V do
       F:=ClosureGroup(K,X);E:=ClosureGroup(K,Y);
       if F=E or Size(F)<>Size(E) then continue;fi;
       Assert(0,not z in E);
       cnt[3]:=cnt[3]+1;
       if Size(K)>1 then cnt[4]:=cnt[4]+1;fi;
      od;
     od;
    od;
   od;
  od;
 od;
 Print("alignment [pairs,equal lines,distinct K products,nonzero K] ",cnt,"\n");
end;;
if not IsBound(PL6test) then PL6test:="cyclic";fi;
if PL6test="cyclic" then PL6cyc();
elif PL6test="line" then PL6line();
elif PL6test="engel" then PL6eng();
elif PL6test="quartic" then PL6quartic();
elif PL6test="length" then PL6length();
elif PL6test="norm" then PL6norm();
elif PL6test="short" then PL6short();
elif PL6test="allclass" then PL6all();
elif PL6test="even" then PL6even();
elif PL6test="lift" then PL6lift();
elif PL6test="align" then PL6align();
else Error("unknown PL6test");fi;
QUIT;
