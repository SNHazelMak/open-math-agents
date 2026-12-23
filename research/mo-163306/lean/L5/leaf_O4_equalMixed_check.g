SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Test the normal-copy implication both for split lines and for
# genuine obstructions. The condition on maximal subgroups is local to T.
EMNormalCopies:=function()
 local st,run,n,i,tor;
 st:=[0,0,0,0,0,0,0];
 tor:=h->Subgroup(h,Filtered(AsList(h),x->IsOne(x^2)));
 run:=function(G)
  local norms,N,T,S,U,ok,gen,x,Y,ext,cosets;
  norms:=NormalSubgroups(G);
  for N in Filtered(norms,h->Index(G,h)=2) do
   T:=tor(N);
   if IsTrivial(T) or T=N then continue;fi;
   ok:=ForAll(MaximalSubgroups(T),h->tor(h)=h);
   st[1]:=st[1]+1;
   if ok then st[2]:=st[2]+1;fi;
   for S in Filtered(norms,h->h<>T and Size(h)=Size(T)) do
    if IdGroup(S)<>IdGroup(T) then continue;fi;
    Assert(0,tor(S)=S and not IsSubgroup(N,S));
    U:=Intersection(S,N);gen:=tor(U);
    Assert(0,Index(S,U)=2 and IsSubgroup(T,gen) and (not ok or gen=U));
    st[3]:=st[3]+1;
    ext:=Filtered(AsList(S),x->IsOne(x^2) and not x in N);
    cosets:=Set(ext,x->Set(AsList(gen),b->b*x));
    if IsOddInt(Length(cosets)) then
     Assert(0,ForAny(ext,x->ForAll(AsList(N),y->Comm(x,y) in gen)));
     st[7]:=st[7]+1;
    fi;
    if IsSubgroup(T,U) then
     x:=First(AsList(S),x->IsOne(x^2) and not x in N);
     Assert(0,IsSubgroup(T,CommutatorSubgroup(N,S)));
     Y:=ClosureGroup(T,x);
     Assert(0,Index(Y,T)=2 and Intersection(Y,N)=T and ClosureGroup(Y,N)=G);
     st[4]:=st[4]+1;
     if ok then st[5]:=st[5]+1;fi;
    else
     Assert(0,gen<>U and not ok);st[6]:=st[6]+1;
    fi;
   od;
  od;
 end;
 for n in [8,16,32] do
  for i in [1..NumberSmallGroups(n)] do run(SmallGroup(n,i));od;
 od;
 run(DirectProduct(DihedralGroup(8),DihedralGroup(8)));
 Print("normal copies: N, good T, alternatives, split, split/good, bad maxima, odd sets: ",st,"\n");
end;;
EMNormalCopies();

# Local controls, not a search for witnesses. Run in a fresh GAP process.
EMCheck:=function()
 local n,i,G,S,st,M,N,D,gs,inv,cs,x,H,w,invG,L,B,E,A,t,g,V,fixed,
       h,u,j,phi,X,imgs,a,b,J,start,planes,cyclic,fr,Y,Z,r;
 start:=Runtime();
 st:=[0,0,0,0,0,0,0];
 inv:=G->Number(AsList(G),x->IsOne(x^2));
 for n in [16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if (n=64 and i mod 11<>0) or (n=128 and i mod 173<>0) then continue;fi;
   if Runtime()-start>24000 then break;fi;
   G:=SmallGroup(n,i);fr:=FrattiniSubgroup(G);
   if Index(G,fr)>16 then continue;fi;
   S:=NormalSubgroups(G); invG:=inv(G);
   planes:=Filtered(S,h->Index(G,h)=4 and IsSubgroup(h,fr));
   cyclic:=Filtered(S,h->Index(G,h)=4 and not IsSubgroup(h,fr));
   for N in planes do
    gs:=Filtered(S,h->Index(G,h)=2 and IsSubgroup(h,N));
    cs:=List(gs,g->inv(g)-inv(N));
    Assert(0,Length(gs)=3 and Sum(cs)=invG-inv(N));st[1]:=st[1]+1;
    if Size(Set(cs))=1 then
     Assert(0,3*cs[1]=invG-inv(N));st[2]:=st[2]+1;
    fi;
    for M in cyclic do
     D:=Intersection(M,N);
     if Index(G,D)<>16 then continue;fi;
     Y:=ClosureGroup(M,fr);
     Assert(0,ForAll(Filtered(AsList(G),x->IsOne(x^2)),x->x in Y));
     if inv(M)=inv(N) and inv(M)=inv(D) then
      Assert(0,Omega(M,2,1)=Omega(D,2,1) and Omega(N,2,1)=Omega(D,2,1));
      st[3]:=st[3]+1;
     fi;
    od;
   od;
   for H in planes do
    B:=Centre(G);
    for w in Filtered(AsList(Centre(H)),w->Centralizer(G,w)=H) do
     if ClosureGroup(B,w)<>Centralizer(G,H) then continue;fi;
     if Index(ClosureGroup(B,w),B)<>2 then continue;fi;
     st[4]:=st[4]+1;
     Assert(0,ForAll(AsList(Centralizer(G,H)),x->x in B or Centralizer(G,x)=H));
     for x in Filtered(AsList(G),x->Index(G,Centralizer(G,x))=2) do
      Assert(0,not IsSubgroup(Centralizer(G,x),H));
      st[5]:=st[5]+1;
     od;
    od;
   od;
   for L in cyclic do
    t:=First(AsList(G),g->not g^2 in L);
    J:=ClosureGroup(L,t^2);
    Assert(0,Index(G,J)=2 and IsNormal(G,J));
    for u in Filtered(AsList(Centralizer(G,L)),u->not IsOne(Comm(u,t))
        and Comm(u,t) in Centre(G) and IsOne(Comm(u,t)^2)) do
     Assert(0,Centralizer(G,u)=J);st[6]:=st[6]+1;
    od;
    if Size(L)=4 then
     Assert(0,IsAbelian(J)); st[7]:=st[7]+1;
    fi;
   od;
  od;
  Print("sample ",n," done, GAP CPU ms ",Runtime()-start,"\n");
 od;
 Print("planes, equal counts, common Omega, F controls, moving class-two, parity, abelian octets: ",st,"\n");

 st:=[0,0];
 for n in [4,8,16,32] do
  for i in [1..NumberSmallGroups(n)] do
   G:=SmallGroup(n,i);S:=NormalSubgroups(G);
   planes:=Filtered(S,h->Index(G,h)=4 and IsElementaryAbelian(G/h));
   cyclic:=Filtered(S,h->Index(G,h)=4 and IsCyclic(G/h));
   for H in planes do for L in cyclic do
    if ClosureGroup(H,L)<>G then continue;fi;
    X:=Intersection(H,L);Y:=G/X;
    Assert(0,Index(H,X)=4 and Index(L,X)=4 and IsCyclic(H/X)
       and IsElementaryAbelian(L/X) and AbelianInvariants(Y)=[2,2,4]);
    st[1]:=st[1]+1;
   od;od;
   if Size(cyclic)>0 and Size(planes)>0 then
    Assert(0,n>=8 and (n>8 or AbelianInvariants(G)=[2,4]));
    st[2]:=st[2]+1;
   fi;
  od;
 od;
 Print("full transports, simultaneous order-four quotients: ",st,"\n");

 # Enumerate automorphism controls including the order-four tight case.
 st:=[0,0,0,0,0];
 for a in [[8],[4,2],[2,2,2],[4,4],[4,2,2],[2,2,2,2],[8,2]] do
  B:=AbelianGroup(IsPcGroup,a);S:=SylowSubgroup(AutomorphismGroup(B),2);
  for t in AsList(S) do
   if Order(t)<4 then continue;fi;
   if Size(B)=8 then
    Assert(0,Order(t)=4 and Centralizer(S,t)=Group(t));st[1]:=st[1]+1;
   fi;
   V:=[];g:=t;
   while not IsOne(g) do
    Add(V,Subgroup(B,Set(AsList(B),x->x^-1*Image(g,x))));g:=g^2;
   od;
   if Size(Last(V))<4 then continue;fi;
   st[2]:=st[2]+1;
   Assert(0,not IsCyclic(Last(V)) and Size(V[1])>=2^(2*Length(V)-1));
   for j in [1..Length(V)-1] do
    Assert(0,Set(AsList(V[j]),x->x*Image(t^(2^(j-1)),x))=Set(AsList(V[j+1])));
    Assert(0,Index(V[j],V[j+1])>=2 and (j=1 or Index(V[j],V[j+1])>=4));
   od;
   if Order(t)<>4 or Size(V[1])<>8 then continue;fi;
   fixed:=Subgroup(B,Filtered(AsList(B),x->Image(t,x)=x));
   st[3]:=st[3]+1;
   Assert(0,Size(V[2])=4 and IsElementaryAbelian(V[2]) and not IsSubgroup(fixed,V[2]));
   Assert(0,Index(B,ClosureGroup(fixed,V[1]))=2);
   for g in AsList(Centralizer(S,t)) do
    if IsOne(g) or not ForAll(AsList(fixed),x->Image(g,x)=x)
       or not ForAll(AsList(B),x->x^-1*Image(g,x) in fixed) then continue;fi;
    Assert(0,Size(Set(AsList(B),x->x^-1*Image(g,x)))=2);
    st[4]:=st[4]+1;
   od;
   if not IsElementaryAbelian(B) then st[5]:=st[5]+1;fi;
  od;
 od;
 Print("order-8 automorphisms, norm tests, tight, kernel lines, nonelementary tight: ",st,"\n");

 # Hyperbolic pair with all nonzero directions of rank two.
 G:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));
 S:=Filtered(NormalSubgroups(G),h->Size(h)=16 and IsElementaryAbelian(h));
 st:=[0,0,0];
 for E in S do for A in S do
  if E=A then continue;fi;
  X:=Centralizer(G,E);
  Assert(0,X=E and ClosureGroup(X,A)=G and Intersection(A,E)=Centre(G));
  for x in AsList(A) do
   if x in X then continue;fi;
   Assert(0,Index(E,Centralizer(E,x))=4);
   Assert(0,Size(Set(AsList(E),b->Comm(b,x)))=4);
   for Z in Filtered(NormalSubgroups(E),h->IsSubgroup(Centralizer(E,x),h)) do
    r:=Index(Agemo(E,2,1),Agemo(Z,2,1));
    Assert(0,Index(E,ClosureGroup(Z,Omega(E,2,1)))=r);
    Assert(0,Size(Set(AsList(Omega(E,2,1)),b->Comm(b,x)))*r>=4);
   od;
   st[1]:=st[1]+1;
  od;
  Assert(0,Index(E,Centralizer(E,A))=Index(A,Intersection(X,A)));
  st[2]:=st[2]+1;
 od;od;
 # Shortest-word transport in small central products, with and without exit.
 for n in [1,2] do
  G:=DirectProduct(List([1..n],i->DihedralGroup(8)));
  gs:=[];
  for i in [1..n] do
   h:=Image(Embedding(G,i));
   a:=First(AsList(h),x->Order(x)=2 and not x in Centre(h));
   b:=First(AsList(h),x->Order(x)=2 and not x in Centralizer(h,a));
   Append(gs,[a,b]);
  od;
  X:=Subgroup(G,gs{Difference([1..2*n],[2])});
  X:=ClosureGroup(X,Centre(G)); E:=Centre(X);
  imgs:=Concatenation(gs{[3..2*n]},[gs[2],gs[1]]);
  phi:=GroupHomomorphismByImages(G,G,gs,imgs);
  Assert(0,IsBijective(phi) and Centralizer(G,E)=X);
  A:=E;B:=E;H:=E;J:=E;
  for i in [1..n] do
   A:=Image(phi,A);B:=PreImage(phi,B);
   H:=ClosureGroup(E,Image(phi,H));J:=ClosureGroup(E,PreImage(phi,J));
   Assert(0,IsSubgroup(X,A)=(i<n) and IsSubgroup(X,B)=(i<n));
   Assert(0,Size(H)*Size(Centralizer(G,H))=Size(G)*Size(Centre(G)));
   Assert(0,Size(J)*Size(Centralizer(G,J))=Size(G)*Size(Centre(G)));
  od;
  Assert(0,Image(phi^n,ClosureGroup(E,B))=ClosureGroup(E,A));
  Assert(0,Index(E,Centralizer(E,B))=Index(ClosureGroup(X,A),X));
  Assert(0,IsTrivial(CommutatorSubgroup(CommutatorSubgroup(E,A),A)));
  st[3]:=st[3]+1;
 od;
 Print("rank-two directions, rank-two paired groups, word controls: ",st,"\n");
end;;
EMCheck();
QUIT;
