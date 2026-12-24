SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
PL7F:=FrattiniSubgroup;;
PL7K:=G->PL7F(PL7F(G));;
PL7Co:=CommutatorSubgroup;;

# Local quartic and defect tests. C is an abelian normal subgroup of G
# in the even part of N; its CD role and the other kernel are not needed.
PL7Row:=function(G,N,D,C,cnt)
 local t,V,A,J,L,Q,Y,K,m,S,F,d,E;
 t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
 V:=ClosureGroup(D,t^2);
 A:=PL7F(D); K:=PL7K(D); Y:=PL7F(DerivedSubgroup(N));
 S:=ClosureGroup(PL7F(C),PL7Co(C,N));
 m:=ClosureGroup(A,S); F:=Intersection(D,PL7F(N));
 J:=PL7Co(PL7F(C),N); L:=PL7Co(PL7F(C),D); Q:=PL7K(C);
 Assert(0,IsSubgroup(F,m) and IsSubgroup(K,L) and IsSubgroup(K,Q));
 Assert(0,PL7F(S)=ClosureGroup(J,Q));
 Assert(0,PL7F(m)=ClosureGroup(K,J));
 Assert(0,Index(ClosureGroup(K,Y),ClosureGroup(K,J))<=Index(F,m));
 Assert(0,PL7K(N)=ClosureGroup(ClosureGroup(K,Y),t^4));
 cnt[1]:=cnt[1]+1;
 if not IsSubgroup(K,Y) then cnt[2]:=cnt[2]+1;fi;
 if Index(F,m)>1 then cnt[3]:=cnt[3]+1;fi;
 if not IsSubgroup(K,J) then cnt[4]:=cnt[4]+1;fi;
 if not IsSubgroup(K,J) and IsSubgroup(Q,L) and PL7Co(PL7F(C),G)=J then
  E:=Subgroup(G,Filtered(AsList(G),x->ForAll(GeneratorsOfGroup(PL7F(C)),u->Comm(u,x) in Q)));
  Assert(0,Intersection(N,E)=V);
  cnt[5]:=cnt[5]+1;
  if Size(Q)>1 then cnt[6]:=cnt[6]+1;fi;
 fi;
 if G=N then
  Assert(0,t^8=One(N));
  for d in AsList(D) do
   Assert(0,(d*t^2)^4=d^4);
   cnt[7]:=cnt[7]+1;
  od;
  if ForAny(AsList(N),x->not x in V and x^4=One(N)) then
   Assert(0,PL7K(N)=ClosureGroup(K,Y));
   cnt[8]:=cnt[8]+1;
  fi;
 fi;
end;;

PL7Quartic:=function()
 local n,i,G,D,E,C,N,cnt,t,s,pairs,act,b,d,u,v,H,K,Q,a;
 cnt:=List([1..8],x->0);
 for n in [8,16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if NilpotencyClassOfGroup(G)>3 or Exponent(Centre(G))>2 then continue;fi;
   Assert(0,Exponent(G)<=8);
   for E in MaximalSubgroups(G) do
    for D in MaximalSubgroups(E) do
     if not IsNormal(G,D) or not IsCyclic(G/D) then continue;fi;
     for C in NormalSubgroups(G) do
      if IsAbelian(C) and IsSubgroup(E,C) and Size(C)>=4 then
       PL7Row(G,G,D,C,cnt);
      fi;
     od;
    od;
   od;
  od;
 od;
 Print("quartic small [rows,Y>K,slack,J>K,parity,parity4,even,odd] ",cnt,"\n");
 # A noncentral order-four shear with simultaneous inversion, and
 # a dihedral factor supplying a nonzero fourth-power coordinate.
 pairs:=Cartesian([0..3],[0..3]);
 act:=f->PermList(List(pairs,x->Position(pairs,List(f(x),z->z mod 4))));
 b:=act(x->x+[1,0]); d:=act(x->x+[0,1]);
 t:=act(x->[x[1],x[2]+x[1]]); s:=act(x->-x);
 H:=Group(b,d,t,s); K:=DihedralGroup(IsPermGroup,16);
 Q:=CyclicGroup(IsPermGroup,2); a:=First(AsList(K),x->Order(x)=8);
 G:=DirectProduct(H,K,Q);
 u:=Embedding(G,1); v:=Embedding(G,2);
 N:=ClosureGroup(Image(u),Image(v));
 D:=ClosureGroup(Image(u,Group(b,d,s)),Image(v));
 C:=ClosureGroup(Image(u,Group(b,d)),Image(v,Group(a)));
 Assert(0,NilpotencyClassOfGroup(G)=3 and Exponent(Centre(G))=2);
 Assert(0,IsNormal(N,D) and Index(N,D)=4 and IsCyclic(N/D));
 cnt:=List([1..8],x->0);
 PL7Row(G,N,D,C,cnt);
 Assert(0,cnt[6]=1 and cnt[3]=0);
 PL7Row(G,N,D,Image(v,Group(a)),cnt);
 Assert(0,cnt[3]=1 and cnt[2]=2);
 Print("quartic controls ",Size(G)," ",cnt,"\n");
end;;

PL7Length:=function()
 local n,i,M,B,D,A,U,S,T,E,R,l,r,c,cnt,g,H,d,co,prod;
 cnt:=[0,0,0,0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   M:=SmallGroup(n,i);
   if IsAbelian(M) or Exponent(Centre(M))>2 then continue;fi;
   c:=NilpotencyClassOfGroup(M);
   for B in NormalSubgroups(M) do
    if not IsAbelian(B) or Size(B)<4 then continue;fi;
    U:=Intersection(Centre(M),B);
    S:=ClosureGroup(U,ClosureGroup(PL7F(B),PL7Co(B,M)));
    l:=LogInt(Index(S,U),2);
    R:=B; r:=0;
    while Size(R)>1 do R:=PL7Co(R,M);r:=r+1;od;
    Assert(0,r<=l+2 and r<=c);
    cnt[1]:=cnt[1]+1;
    if r=l+2 then cnt[2]:=cnt[2]+1;fi;
    if l=2 and not IsCyclic(S/U) then
     cnt[3]:=cnt[3]+1;
     if Size(PL7F(S))=4 and not IsSubgroup(U,PL7F(B)) then
      Assert(0,Size(PL7K(B))>1);
      cnt[4]:=cnt[4]+1;
     fi;
     H:=Centralizer(M,B);
     for g in RightTransversal(M,H) do
      d:=1;
      while not g^d in H do d:=d*2;od;
      if d<4 or Index(B,Centralizer(B,g^(d/2)))<4 then continue;fi;
      co:=PL7Co(B,Group(g^2));
      Assert(0,Size(co)>=(d/2)^2 and IsSubgroup(PL7Co(S,Group(g)),co));
      cnt[7]:=cnt[7]+1;
      for T in MaximalSubgroups(B) do
       if IsSubgroup(T,PL7Co(B,Group(g))) then
        Assert(0,IsSubgroup(PL7Co(T,Group(g)),co));
        cnt[8]:=cnt[8]+1;
       fi;
      od;
     od;
    fi;
    E:=Subgroup(B,Filtered(AsList(B),b->ForAll(GeneratorsOfGroup(M),g->Comm(b,g) in U)));
    for D in MaximalSubgroups(M) do
     if IsSubgroup(D,B) then continue;fi;
     A:=PL7F(D); T:=Intersection(B,D);
     if IsSubgroup(U,Intersection(A,S)) and IsSubgroup(T,U) and not IsSubgroup(T,E) then
      Assert(0,IsSubgroup(E,T));
      cnt[5]:=cnt[5]+1;
     fi;
     if r<c then
      Assert(0,LowerCentralSeriesOfGroup(M)[r+1]=LowerCentralSeriesOfGroup(D)[r+1]);
      cnt[6]:=cnt[6]+1;
     fi;
    od;
   od;
  od;
 od;
 Print("length [marks,tight,plane,doubles,weak,proper,action,operator] ",cnt,"\n");
 D:=DihedralGroup(16); g:=First(AsList(D),x->Order(x)=8);
 prod:=DirectProduct(D,D);
 B:=Group(Image(Embedding(prod,1),g),Image(Embedding(prod,2),g));
 U:=Centre(prod); S:=ClosureGroup(U,ClosureGroup(PL7F(B),PL7Co(B,prod)));
 Assert(0,Index(S,U)=4 and Exponent(S/U)=2 and Size(PL7F(S))=4 and Size(PL7K(B))=4);
 B:=Group((1,2),(3,4),(5,6),(7,8)); g:=(1,3,5,7)(2,4,6,8);
 T:=PL7Co(B,Group(g));
 co:=PL7Co(B,Group(g^2));
 Assert(0,Size(co)=4 and co=PL7Co(T,Group(g)) and Size(T)=8);
 Print("double/action controls ",[Size(prod),Size(ClosureGroup(B,g))],"\n");
end;;

# Test the local double-commutator step on normal abelian pairs.
PL7Triples:=function()
 local G,n,i,pairs,B,C,U,D,V,F,b,d,h,x,t,cnt;
 cnt:=[0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 11<>2 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) or NilpotencyClassOfGroup(G)>3 or Exponent(Centre(G))>2 then continue;fi;
   pairs:=Filtered(NormalSubgroups(G),B->IsAbelian(B) and Size(B)>=4);
   for B in pairs do
    for C in pairs do
     V:=PL7Co(B,C);
     if Size(V)=1 or Exponent(V)>2 then continue;fi;
     D:=Centralizer(G,B);
     F:=Subgroup(G,Filtered(AsList(G),x->ForAll(GeneratorsOfGroup(C),c->Comm(c,x) in D)));
     U:=Intersection(V,Centralizer(G,F));
     if Index(V,U)>2 then continue;fi;
     cnt[1]:=cnt[1]+1;
     for b in GeneratorsOfGroup(B) do
      for d in GeneratorsOfGroup(F) do
       h:=Comm(b,d);
       Assert(0,Index(C,Centralizer(C,h))<=2);
       for x in GeneratorsOfGroup(C) do
        Assert(0,Comm(h,x)=Comm(Comm(b,x),d));
        cnt[2]:=cnt[2]+1;
        if Comm(h,x)<>One(G) then cnt[3]:=cnt[3]+1;fi;
       od;
      od;
     od;
     for t in GeneratorsOfGroup(G) do
      if not IsSubgroup(Centralizer(G,C),PL7Co(B,Group(t))) then continue;fi;
      for x in GeneratorsOfGroup(C) do
       for b in GeneratorsOfGroup(B) do
        Assert(0,Comm(Comm(b,x),t)=Comm(b,Comm(x,t)));
        cnt[4]:=cnt[4]+1;
        if Comm(Comm(b,x),t)<>One(G) then cnt[5]:=cnt[5]+1;fi;
       od;
      od;
     od;
    od;
   od;
  od;
 od;
 Print("triple [pairs,jacobi,nonzero,transport,nonzero] ",cnt,"\n");
end;;

# The two-plane calculation after quotienting by Phi(N) R.
PL7Graphs:=function()
 local S,u,p,q,a,b,c,d,H,L,M,st,g,T;
 S:=ElementaryAbelianGroup(8);
 u:=S.1; p:=S.2; q:=S.3;
 st:=[0,0,0,0];
 for a in [One(S),u] do
  for b in [One(S),u] do
   for c in [One(S),u] do
    for d in AsList(S) do
     H:=Group(p*a,q*b);L:=Group(p*a*u,q*b*c);
     M:=Group(u,d);
     st[1]:=st[1]+1;
     if Size(M)<>4 then continue;fi;
     for g in AsList(S) do
      st[2]:=st[2]+1;
      if Size(ClosureGroup(H,g))=4 and Size(ClosureGroup(L,g*d))=4 then
       Assert(0,H<>L and ClosureGroup(H,L)=S and not u in H and not u in L);
       st[3]:=st[3]+1;
       for T in NormalSubgroups(S) do
        if not u in T then continue;fi;
        if Size(Intersection(M,T))=Size(Intersection(H,T)) then
         Assert(0,Size(T)=8 or (Size(T)=4 and not d in T));
         st[4]:=st[4]+1;
        fi;
       od;
      fi;
     od;
    od;
   od;
  od;
 od;
 Print("graph [data,mixed,equal,flags] ",st,"\n");
end;;

# Low rank weak lift and even action test. Restrict the supplement
# test to one normal abelian C per cyclic quotient for speed.
PL7Extra:=function()
 local n,i,G,B,C,D,t,W,S,U,O,F,V,J,K,z,r,a,d,x,y,A,stats;
 stats:=[0,0,0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 4<>1 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) or Exponent(Centre(G))>2 then continue;fi;
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) or Size(B)<4 then continue;fi;
    U:=Intersection(B,Centre(G));
    S:=ClosureGroup(U,ClosureGroup(PL7F(B),PL7Co(B,G)));
    O:=Subgroup(B,Filtered(AsList(S),x->x^2=One(G)));
    if Index(O,U)<=2 then
     F:=Centralizer(B,PL7F(G));
     for x in AsList(F) do
      if x^2 in U then
       Assert(0,ForAll(GeneratorsOfGroup(G),g->Comm(x,g) in U));
       stats[1]:=stats[1]+1;
       if Index(O,U)=2 and not x in U then stats[2]:=stats[2]+1;fi;
      fi;
     od;
    fi;
   od;
   if NilpotencyClassOfGroup(G)>3 then continue;fi;
   for V in MaximalSubgroups(G) do
    for D in MaximalSubgroups(V) do
     if not IsNormal(G,D) or not IsCyclic(G/D) then continue;fi;
     C:=First(NormalSubgroups(G),C->IsSubgroup(V,C) and IsAbelian(C) and not IsSubgroup(D,C) and IsSubgroup(Centralizer(G,C),PL7F(G)));
     if C=fail then continue;fi;
     stats[3]:=stats[3]+1;
     if ForAny(AsList(G),g->not g in V and Order(g)=4) then
      Assert(0,IsSubgroup(PL7F(D),PL7F(C)));
      stats[4]:=stats[4]+1;
     fi;
     K:=ClosureGroup(PL7F(C),PL7Co(C,D));
     for J in MaximalSubgroups(G) do
      if IsSubgroup(J,C) then continue;fi;
      Assert(0,IsSubgroup(ClosureGroup(PL7F(J),K),PL7F(D)));
      stats[5]:=stats[5]+1;
      if not IsSubgroup(PL7F(J),PL7F(D)) then stats[6]:=stats[6]+1;fi;
     od;
     for x in AsList(G) do
      if not x in V and not x^2 in D then
       for d in GeneratorsOfGroup(D) do
        Assert(0,Comm(x^2,d)^2=One(G));
        stats[7]:=stats[7]+1;
       od;
      fi;
     od;
    od;
   od;
  od;
 od;
 Print("extra [weak,noncentral,marks,odd,supplements,strict,even] ",stats,"\n");
end;;

PL7Radical:=function()
 local n,i,G,D,N,B,H,t,R,Q,Z,A,b,d,g,s,cnt,rad,pairs,act,a,c,omega,hits;
 rad:=Y->Subgroup(Y,Filtered(AsList(Y),x->ForAll(GeneratorsOfGroup(Y),y->Comm(x,y)^2=One(Y))));
 omega:=Y->Subgroup(Y,Filtered(AsList(Y),x->x^2=One(Y)));
 hits:=[0,0];
 cnt:=[0,0,0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if NilpotencyClassOfGroup(G)>3 or Exponent(Centre(G))>2 or Exponent(G)<>8 then continue;fi;
   R:=rad(G);
   Assert(0,ForAll(AsList(R),x->ForAll(AsList(G),y->Comm(x,y)^2=One(G))));
   cnt[1]:=cnt[1]+1;
   for H in MaximalSubgroups(G) do
    for D in MaximalSubgroups(H) do
     if not IsNormal(G,D) or not IsCyclic(G/D) then continue;fi;
     if IsSubgroup(PL7K(D),PL7F(DerivedSubgroup(G))) then continue;fi;
     Q:=Intersection(D,R);
     t:=First(AsList(G),x->not x in H);
     Assert(0,IsSubgroup(H,R) and Index(R,Q)=2 and ClosureGroup(Q,t^2)=R);
     Assert(0,PL7Co(DerivedSubgroup(Q),G)=PL7Co(DerivedSubgroup(R),G));
     Assert(0,PL7Co(PL7F(Q),G)=PL7Co(PL7F(R),G));
     Assert(0,PL7Co(PL7Co(R,G),R)=PL7Co(PL7Co(Q,G),Q));
     cnt[2]:=cnt[2]+1;
     if ForAny(AsList(G),x->not x in H and Order(x)=4) then
      Assert(0,ForAny(AsList(R),x->not x in D and Order(x)=2));
      A:=PL7Co(omega(PL7F(G)),R);
      Assert(0,IsSubgroup(ClosureGroup(DerivedSubgroup(Q),A),DerivedSubgroup(R)));
      if DerivedSubgroup(Q)<>DerivedSubgroup(R) then hits[1]:=hits[1]+1;fi;
      cnt[3]:=cnt[3]+1;
     fi;
    od;
    N:=H;
    Z:=PL7F(DerivedSubgroup(N));
    b:=First(AsList(G),x->not x in N);
    if ForAny(GeneratorsOfGroup(N),y->not Comm(b,y)^2 in Z) then
     Q:=rad(N);
     Assert(0,R=Intersection(Q,Subgroup(G,Filtered(AsList(G),x->Comm(x,b)^2=One(G)))));
     cnt[4]:=cnt[4]+1;
     if R=Q then cnt[5]:=cnt[5]+1;fi;
    fi;
    for d in GeneratorsOfGroup(PL7F(G)) do
     if not d^2 in PL7K(N) and d^2 in PL7F(N) then
      Assert(0,omega(ClosureGroup(PL7F(N),d))=omega(PL7F(N)));
      hits[2]:=hits[2]+1;
     fi;
    od;
   od;
   A:=PL7F(G);
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) or not IsSubgroup(Centralizer(G,B),A) then continue;fi;
    for b in GeneratorsOfGroup(B) do
     for d in AsList(R) do
      s:=Comm(b,d);
      Assert(0,Comm(s,d)=One(G) and Comm(b^2,d)=One(G));
      for g in GeneratorsOfGroup(G) do
       Assert(0,Comm(s,g)=Comm(Comm(b,g),d));
       cnt[6]:=cnt[6]+1;
       if Comm(s,g)<>One(G) then cnt[7]:=cnt[7]+1;fi;
      od;
     od;
    od;
   od;
  od;
 od;
 Print("radical [groups,cyclic,odd,line,equality,exchange,nonzero] ",cnt,"\n");
 Print("finish [strict-derived,omega-exclusion] ",hits,"\n");
 # Two copies of the shear, with the same operator. Retain the
 # square of the extra generator in N so the extension has index 2.
 pairs:=Cartesian([0..3],[0..3]);
 act:=f->PermList(List(pairs,x->Position(pairs,List(f(x),z->z mod 4))));
 b:=act(x->x+[1,0]); t:=act(x->[x[1],x[2]+x[1]]); a:=act(x->-x);
 H:=Group(b,t,a);
 D:=DirectProduct(H,H);
 c:=Image(Embedding(D,2),b); b:=Image(Embedding(D,1),b);
 t:=Image(Embedding(D,1),t)*Image(Embedding(D,2),t);
 a:=Image(Embedding(D,1),a)*Image(Embedding(D,2),a);
 G:=Group(b,c,t,a); N:=Group(b^2,c,t,a,Comm(b,t));
 Assert(0,Index(G,N)=2 and NilpotencyClassOfGroup(G)=3 and Exponent(Centre(G))=2);
 Assert(0,not Comm(b,t)^2 in PL7F(DerivedSubgroup(N)));
 Assert(0,rad(G)=rad(N));
 Assert(0,PL7Co(omega(PL7F(G)),rad(G))=PL7Co(omega(PL7F(N)),rad(N)));
 Print("radical equality control ",[Size(G),Size(N),Size(rad(N))],"\n");
 # The same odd generator acts on an elementary Jordan block of
 # length three. Its square contributes an extra derived direction.
 b:=act(x->x+[1,0]); t:=act(x->[x[1],x[2]+x[1]]); a:=act(x->-x);
 pairs:=Cartesian([0..1],[0..1],[0..1]);
 act:=f->PermList(List(pairs,x->Position(pairs,List(f(x),z->z mod 2))));
 s:=act(x->[x[1],x[2]+x[1],x[3]+x[2]]); c:=act(x->x+[1,0,0]);
 H:=DirectProduct(Group(b,t,a),Group(c,s));
 G:=Group(Image(Embedding(H,1),b),Image(Embedding(H,1),a),Image(Embedding(H,2),c),Image(Embedding(H,1),t)*Image(Embedding(H,2),s));
 D:=ClosureGroup(DerivedSubgroup(G),Group(GeneratorsOfGroup(G){[1..3]}));
 Assert(0,Index(G,D)=4 and IsCyclic(G/D) and NilpotencyClassOfGroup(G)=3 and Exponent(Centre(G))=2);
 R:=rad(G); Q:=Intersection(R,D);
 A:=PL7Co(omega(PL7F(G)),R);
 Assert(0,Index(R,Q)=2 and Index(DerivedSubgroup(R),DerivedSubgroup(Q))=2);
 Assert(0,IsSubgroup(ClosureGroup(DerivedSubgroup(Q),A),DerivedSubgroup(R)));
 Print("strict-derived control ",[Size(G),Size(R),Size(DerivedSubgroup(R)),Size(DerivedSubgroup(Q)),Size(A)],"\n");
end;;

if not IsBound(PL7only) or PL7only="radical" then PL7Radical();fi;
if not IsBound(PL7only) or PL7only="base" then
 PL7Quartic();
 PL7Length();
 PL7Graphs();
fi;
if not IsBound(PL7only) or PL7only="triple" then PL7Triples();fi;
if not IsBound(PL7only) or PL7only="extra" then PL7Extra();fi;
