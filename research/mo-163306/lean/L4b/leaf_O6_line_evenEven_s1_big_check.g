SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# The CD calculation in L4 is on an abelian normal subgroup, not assumed elementary.
Read("lean/L3/yes_leaf_O6/cand_10.g");;
O6bSeed := function(data)
  local P,M,N,h,D,E,pr,all,tight,cd,A,H,HM,G,top,roots;
  P:=data[1]; M:=data[2]; N:=data[3]; h:=data[4];
  D:=Intersection(M,N); G:=List(h,x->ClosureGroup(N,x));
  E:=Subgroup(P,Pcgs(P){[6..13]});
  pr:=NaturalHomomorphismByNormalSubgroup(P,E);
  all:=List(AllSubgroups(Image(pr)),V->PreImage(pr,V));
  Assert(0,IsAbelian(E) and IsSubset(D,E) and ForAll(all,V->Index(V,E)<=Index(E,Centralizer(E,V))));
  tight:=Filtered(all,V->Index(V,E)=Index(E,Centralizer(E,V)));
  cd:=function(Y)
    local T,V;
    T:=E;
    for V in tight do if IsSubset(Y,V) then T:=ClosureGroup(T,V); fi; od;
    Assert(0,Size(T)*Size(Centralizer(Y,T))=Size(E)^2);
    return T;
  end;
  A:=cd(D); H:=cd(N); HM:=cd(M); top:=List(G,cd);
  roots:=X->Number(AsList(X),x->x^2=One(P));
  Assert(0,Index(D,A)=2 and Index(HM,A)=2 and Index(H,A)=2 and A=E and not IsElementaryAbelian(A));
  Assert(0,ForAll([1..3],j->h[j] in top[j] and not h[j] in H));
  Assert(0,List(h,x->x^2 in M)=[false,true,true]);
  Print("Seed [D:A],q,exp(A)=", [Index(D,A),Index(HM,A),Exponent(A)],
    " top lift even=", List(h,x->x^2 in M), " roots=",List(Concatenation([M,N],G),roots),"\n");
end;;
O6bSeed(O6Mark11());

# Check the quotient argument on every centre with at most one involution.
# The factor C2 is represented by b in (Y,b); elementary planes are generated
# by distinct nonidentity elements of the elementary centre.
O6bPlanes := function(n)
  local Y,c,t,r,b,els,active,j,x,y,z;
  t:=0; r:=0; active:=0;
  for j in [1..NrSmallGroups(n)] do
    Y:=SmallGroup(n,j); c:=Filtered(AsList(Centre(Y)),x->x^2=One(Y));
    if Length(c)<>2 then continue; fi;
    t:=t+1; b:=DirectProduct(Y,CyclicGroup(2));
    els:=Filtered(AsList(Centre(b)),x->Order(x)=2);
    Assert(0,Length(els)=3);
    for x in els do for y in els do
      if x=y then continue; fi;
      z:=x*y;
      if Order(Image(Projection(b,2),z))=2 then
        Assert(0,not z in FrattiniSubgroup(b));
        active:=active+1;
      else
        Assert(0,Order(Image(Projection(b,2),x))=2 and Order(Image(Projection(b,2),y))=2);
        r:=r+1;
      fi;
    od; od;
  od;
  Print("order ",n," unique central involution / both odd / mixed = ",[t,r,active],"\n");
end;;
for n in [4,8,16,32,64,128] do O6bPlanes(n); od;

# Work in small group sections V x I.  All endomorphisms of a 3-dimensional
# binary space with square zero, and all commuting pairs thereof.
O6bTensor := function()
  local V,basis,Z,mat,ops,A,B,r,count,F,X,x,k;
  V:=GF(2)^3; Z:=NullMat(3,3,GF(2));
  mat:=Tuples(AsList(V),3); ops:=Filtered(mat,A->A*A=Z);
  count:=[0,0,0];
  for A in ops do for B in ops do
    if A*B<>B*A then continue; fi;
    count[1]:=count[1]+1;
    F:=Subspace(V,A); X:=Subspace(V,Concatenation(A,B));
    if B*A=Z then
      Assert(0,ForAll(B,x->x*A=Zero(V)));
      Assert(0,ForAll(B,x->x*B=Zero(V)));
      Assert(0,ForAll(AsList(X),x->x*A in F and x*B in F));
      count[2]:=count[2]+1;
    fi;
  od; od;
  V:=GF(2)^4; basis:=BasisVectors(Basis(V));
  A:=NullMat(4,4,GF(2)); B:=NullMat(4,4,GF(2));
  A[1]:=basis[3]; B[2]:=basis[4];
  for r in Filtered(AsList(V),x->x<>Zero(V)) do
    for k in [0,1] do for x in AsList(V) do
      if x*A+k*r=x*B+k*r and x*A+k*r<>Zero(V) then
        Assert(0,k=1 and x*A+k*r=r);
        count[3]:=count[3]+1;
      fi;
    od; od;
  od;
  Print("commuting pairs / central output / shared vector = ",count,"\n");
end;;
O6bTensor();

# A mixed-model pair of actions on the two bottoms of order 64. The map
# sends k -> v, a' -> w and fixes the common four-space; both added
# operators have the same character. This tests rank-one replacement, not
# a witness. Vary the choice of k by every element of I.
O6bMixed := function()
  local V,b,h,d,j,y,k,rank,L,Y,I,old,other,v,matches;
  V:=GF(2)^6; b:=BasisVectors(Basis(V));
  h:=NullMat(6,6,GF(2)); d:=NullMat(6,6,GF(2)); j:=NullMat(6,6,GF(2));
  h[1]:=b[2]; h[6]:=b[3]; d[1]:=b[4]; j[5]:=b[4]; j[6]:=b[2];
  y:=NullMat(6,6,GF(2)); y[1]:=b[2]; y[5]:=b[3];
  rank:=function(x,a) return RankMat([x*a,x*d]); end;
  I:=Subspace(V,b{[1..5]});
  L:=Collected(List(AsList(V),x->rank(x,h)));
  Y:=Collected(List(AsList(V),x->rank(x,y)));
  Assert(0,L=Y);
  old:=Collected(List(AsList(I),x->rank(x,h)));
  other:=Collected(List(AsList(Subspace(V,b{[1,2,3,4,6]})),x->rank(x,y)));
  Assert(0,old=other);
  matches:=0;
  for k in List(AsList(I),x->x+b[6]) do
    if rank(k,h)=1 then
      v:=k;
      if v*j<>b[2] then v:=v+b[5]; fi;
      Assert(0,v*j=b[2] and v*h=b[3] and rank(v,h)=1);
      matches:=matches+1;
    fi;
  od;
  Assert(0,matches>0);
  Print("mixed bottom ranks ",L," restricted ",old," adjusted supplements ",matches,"\n");
end;;
O6bMixed();

# Binary module controls: the two active pair-products in the M model
# are allocated independently. Basis k,x1,x2,c1,c2,z1,z2. In the N
# model use a regular module of C2^2 and a third, radical, generator.
O6bRadicals := function()
  local n,V,b,ops,l,adj,r,rad,comm,i,j,x,z,zero,bits,full;
  n:=7; V:=GF(2)^n; b:=BasisVectors(Basis(V)); zero:=NullMat(n,n,GF(2));
  bits:=Tuples([0,1],3);
  for adj in [[0,0],[1,0],[0,1],[1,1],[2,2]] do
    ops:=List([1..3],i->NullMat(n,n,GF(2)));
    if adj[1]=2 then
      ops[1][1]:=b[2]; ops[1][3]:=b[4]; ops[2][1]:=b[3]; ops[2][2]:=b[4];
      ops[3][5]:=b[6];
      l:=1;
    else
      for i in [1,2] do
        ops[i][1]:=b[3+i]; ops[i][1+i]:=b[5+i]; ops[3][3+i]:=adj[i]*b[5+i];
      od;
      ops[3][1]:=adj[1]*b[2]+adj[2]*b[3];
      l:=Sum(adj);
    fi;
    Assert(0,ForAll(ops,x->x*x=zero and ForAll(ops,z->z*x=x*z)));
    full:=List(bits,x->Product(List([1..3],i->IdentityMat(n,GF(2))+x[i]*ops[i]))-IdentityMat(n,GF(2)));
    comm:=Concatenation(ops);
    r:=RankMat(Concatenation(List(ops,x->comm*x)));
    rad:=Filtered([1..8],j->ForAll(comm,x->x*full[j]=Zero(V)));
    Assert(0,r=l and Length(rad)=[8,2,1][l+1]);
    Print("pair pattern ",adj," second rank ",r," radical ",bits{rad},"\n");
  od;
end;;
O6bRadicals();
QUIT;
