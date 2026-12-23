# GAP 4.16; local implications, not a simultaneous witness search.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
PL4F:=FrattiniSubgroup;;
PL4K:=G->PL4F(PL4F(G));;
PL4O:=A->Subgroup(A,Filtered(AsList(A),x->x^2=One(A)));;
PL4C:=CommutatorSubgroup;;

# The index-two layer calculation, with only its local hypotheses.
PL4action:=function()
 local stats,n,i,M,B,U,S,H,p,y,rho,g,mu,x;
 stats:=[0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 9<>1 then continue;fi;
   M:=SmallGroup(n,i);
   if IsAbelian(M) or Exponent(Centre(M))<>2 then continue;fi;
   for B in NormalSubgroups(M) do
    if not IsAbelian(B) then continue;fi;
    U:=Intersection(B,Centre(M));
    S:=ClosureGroup(U,ClosureGroup(PL4F(B),PL4C(B,M)));
    if Index(S,U)<>2 then continue;fi;
    stats[1]:=stats[1]+1;
    p:=First(AsList(S),x->not x in U);
    H:=Centralizer(M,B);
    if not ForAll(RightTransversal(M,H),g->g in H or Index(B,Centralizer(B,g))>=4) then continue;fi;
    stats[2]:=stats[2]+1;
    Assert(0,IsSubgroup(H,PL4F(M)));
    rho:=Filtered(AsList(B),x->x^2 in U);
    for g in RightTransversal(M,H) do
     y:=Comm(p,g);
     mu:=Filtered(AsList(B),x->Comm(x,g) in U);
     if y<>One(B) then
      Assert(0,Set(rho)=Set(mu));
     else
      Assert(0,Length(mu)=Size(B));
     fi;
    od;
    if IsSubgroup(U,PL4C(B,M)) then continue;fi;
    stats[3]:=stats[3]+1;
    Assert(0,Order(p)=4 and PL4C(S,M)=Group(p^2) and PL4K(B)=Group(p^2));
    if Size(PL4K(B))>1 then stats[4]:=stats[4]+1;fi;
   od;
  od;
 od;
 Print("action [layer, fixed bound, noncentral, nonzero fourth powers] ",stats,"\n");
end;;

# Check the one-line square dichotomy on abelian normal extensions.
PL4lines:=function()
 local stats,n,i,G,N,B,b,q,U,C,Q,A,F,K,Om;
 stats:=[0,0,0,0,0];
 for n in [16,32] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   for N in MaximalSubgroups(G) do
    K:=PL4K(N);F:=PL4F(N);
    for B in NormalSubgroups(G) do
     if IsSubgroup(N,B) or not IsAbelian(B) then continue;fi;
     b:=First(AsList(B),x->not x in N);
     Q:=PL4C(B,N);
     if not IsSubgroup(Centralizer(G,F),Q) then continue;fi;
     A:=ClosureGroup(Group(b^2),Subgroup(B,List(AsList(N),x->Comm(b,x))));
     Assert(0,PL4F(G)=ClosureGroup(F,A));
     Assert(0,PL4K(G)=ClosureGroup(K,PL4F(A)));
     stats[1]:=stats[1]+1;
     if PL4K(G)<>K then stats[2]:=stats[2]+1;fi;
     U:=PL4O(Intersection(A,Centre(N)));
     if Index(A,U)>4 then continue;fi;
     for q in GeneratorsOfGroup(A) do
      if ClosureGroup(U,q)<>A then continue;fi;
      stats[3]:=stats[3]+1;
      Assert(0,PL4K(G)=ClosureGroup(K,q^2));
      if q^2 in K then continue;fi;
      stats[4]:=stats[4]+1;
      for C in [Intersection(B,N),Centre(N)] do
       if not IsSubgroup(C,U) then continue;fi;
       Om:=PL4O(Intersection(C,PL4F(G)));
       Assert(0,Om=ClosureGroup(U,PL4O(Intersection(C,F))));
       stats[5]:=stats[5]+1;
      od;
     od;
    od;
   od;
  od;
 od;
 Print("lines [extensions, enlarged, cyclic mod U, extra square, omega tests] ",stats,"\n");
end;;

# Nontrivial centralizer-cut control: b^t=bq, b^d=b^-1;
# [d,t] moves b, and q^2 lies outside the shared double Frattini.
PL4cut:=function()
 local X,perm,b,q,d,t,w,u,z,s,N,D,G,C,K,O,L;
 X:=Cartesian([0..3],[0..3],[0..3]);
 perm:=f->PermList(List(X,x->Position(X,List(f(x),a->a mod 4))));
 b:=perm(x->x+[1,0,0]); q:=perm(x->x+[0,1,0]);
 d:=perm(x->[-x[1],x[2],x[3]]);
 t:=perm(x->[x[1],x[2]+x[1],x[3]+1]);
 s:=(65,66,67,68,69,70,71,72);
 w:=Comm(d,t);u:=b^2;z:=q^2;
 C:=Group(w,u,z);D:=Group(w,u,q,d,s);N:=ClosureGroup(D,t);G:=ClosureGroup(N,b);
 K:=PL4K(D);O:=PL4O(Intersection(C,PL4F(G)));L:=Centralizer(G,O);
 Assert(0,Comm(b,t)=q and Comm(b,d)=u and Comm(t,u)=z and Comm(w,b)=z);
 Assert(0,Index(N,D)=4 and Index(G,N)=2 and IsNormal(G,C) and IsAbelian(C));
 Assert(0,K=PL4K(N) and Size(K)=2 and not z in K and PL4K(G)=ClosureGroup(K,z));
 Assert(0,w in PL4F(N) and O=C and L=ClosureGroup(D,t^2) and PL4K(L)=K);
 Print("cut [G,N,D,Omega,centralizer,K(G),K(cut)] ",List([G,N,D,O,L,PL4K(G),PL4K(L)],Size),"\n");
end;;
PL4tests:=function()
 local n,i,G,N,D,B,b,t,d,J,F,K,U,E,X,L,Y,Z,A,H,st,r,s,y,z,x,a,c,
       bits,bits0,bits1,bits2,lines;
 st:=[0,0,0,0,0,0];
 for n in [16,32] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   N:=First(MaximalSubgroups(G),H->not IsAbelian(H));
   if N=fail then continue;fi;
   D:=First(MaximalSubgroups(N),H->IsNormal(G,H));
   t:=First(AsList(N),x->not x in D);
   F:=PL4F(N);K:=PL4K(N);L:=DerivedSubgroup(N);Y:=PL4F(L);
   for B in NormalSubgroups(G) do
    if IsSubgroup(N,B) or not IsAbelian(B) then continue;fi;
    b:=First(AsList(B),x->not x in N);
    d:=Comm(b,t);
    A:=Subgroup(B,List(AsList(D),x->Comm(b,x)));
    E:=ClosureGroup(A,b^2);X:=ClosureGroup(A,d);
    Assert(0,DerivedSubgroup(G)=ClosureGroup(L,X));
    Assert(0,PL4F(G)=ClosureGroup(F,ClosureGroup(E,d)));
    st[1]:=st[1]+1;
    if IsSubgroup(Centralizer(G,L),X) then
     Assert(0,PL4F(DerivedSubgroup(G))=ClosureGroup(Y,PL4F(X)));
     st[2]:=st[2]+1;
    fi;
    if not IsSubgroup(K,PL4F(E)) or not IsSubgroup(K,PL4C(F,E)) then continue;fi;
    J:=ClosureGroup(F,E);
    if not d in J or (d^2 in K and ForAll(GeneratorsOfGroup(F),x->Comm(d,x) in K)) then
     Assert(0,PL4F(Intersection(PL4F(G),J))=K);
     st[3]:=st[3]+1;
    fi;
    if d^2 in K and ForAll(GeneratorsOfGroup(F),x->Comm(d,x) in K) then
     Assert(0,PL4K(G)=K);st[4]:=st[4]+1;
    fi;
   od;
  od;
 od;
 # Two-bit restrictions in (5), (9), modulo the common subgroup.
 bits:=Tuples([0,1],3);bits0:=[0,0,0];
 for z in bits do
  for s in bits do
   r:=List(z+s,x->x mod 2);
   if not bits0 in [z,s,r] then
    Assert(0,Length(Set([z,s,r]))=3);st[5]:=st[5]+1;
   fi;
   for y in bits do
    if y=bits0 or z=bits0 then continue;fi;
    if s in [bits0,y] and r in [bits0,y] then
     Assert(0,z=y);st[6]:=st[6]+1;
    fi;
   od;
  od;
 od;
 Print("additional [products, derived squares, intersection, kernel, deep, shallow] ",st,"\n");
end;;
PL4tests();;
PL4cut();;
PL4action();;
PL4lines();;
QUIT;
