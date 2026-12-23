# Run in GAP from research/mo-163306. These are local tests, not witnesses.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;
O4Phi:=FrattiniSubgroup;;
O4J2:=G->ClosureGroup(O4Phi(O4Phi(G)),CommutatorSubgroup(O4Phi(G),G));;

# Translations on C8 x C4 (independent) or C8 x C2 x C2 (dependent),
# extended by a disjoint four-cycle recording the projection of t.
O4Actions:=function(independent)
 local coords,perm,x,v,u,p,y,t,l,D,M,N,B,lines,J,G,s1,s2,s3,s4,b;
 if independent then coords:=Cartesian([0..7],[0..3],[0]);
 else coords:=Cartesian([0..7],[0..1],[0..1]);fi;
 perm:=f->PermList(List(coords,a->Position(coords,f(a[1],a[2],a[3]))));
 x:=perm(function(i,j,k) return [(i+1) mod 8,j,k];end);
 if independent then
  v:=perm(function(i,j,k) return [i,(j+1) mod 4,k];end);
  u:=v^2;
  t:=perm(function(i,j,k) return [(i+2*j) mod 8,j,k];end);
  l:=perm(function(i,j,k) return [(3*i) mod 8,(3*j) mod 4,k];end);
 else
  v:=perm(function(i,j,k) return [i,1-j,k];end);
  u:=perm(function(i,j,k) return [i,j,1-k];end);
  t:=perm(function(i,j,k) return [(i+4*k) mod 8,j,k];end);
  l:=perm(function(i,j,k) return [(3*i) mod 8,j,k];end);
 fi;
 t:=t*(33,34,35,36);p:=x^2;y:=p^2;
 B:=Group(x,v,u);D:=Group(p,u,l);M:=Group(x,v,u,l);N:=Group(p,u,l,t);
 J:=Group(p,u,l,t^2);
 Assert(0,IsAbelian(B) and Comm(t,l)=() and Comm(u,t)=y and Comm(p,l)=y);
 Assert(0,Intersection(M,N)=D and Size(M)=Size(N) and AbelianInvariants(N/D)=[4]);
 Assert(0,O4Phi(O4Phi(M))=Group(y) and Size(O4Phi(O4Phi(N)))=1);
 lines:=List([x,v,x*v],b->ClosureGroup(N,b));
 s1:=List(lines,G->Size(O4Phi(CommutatorSubgroup(J,G))));
 s2:=List(lines,G->Size(O4Phi(O4Phi(G))));
 s3:=List(lines,G->Size(CommutatorSubgroup(O4Phi(N),G)));
 s4:=List(lines,G->Size(O4J2(G)));
 Assert(0,s1=[2,1,2]);
 for G in lines do
  Assert(0,IsSubgroup(ClosureGroup(O4Phi(N),Group(p,u)),Intersection(O4Phi(G),J)));
 od;
 if independent then
  Assert(0,s2=[2,2,2] and s3=[1,2,2] and s4=[2,2,2]);
 else
  Assert(0,s2=[2,1,2]);
 fi;
 Print("operators [order, independent, even, squares, mixed, J2] ",
       [Size(ClosureGroup(M,N)),independent,s1,s2,s3,s4],"\n");
end;;

# Check the cubic differences for both actions of t on <l>.
O4Fourth:=function(invert)
 local coords,perm,X,x,v,r,p,y,u,l,t,M,N,lines,K,values;
 coords:=Tuples([0,1],6);
 perm:=f->PermList(List(coords,a->Position(coords,List(f(a),z->z mod 2))));
 X:=List(IdentityMat(6),row->perm(a->a+row));
 x:=X[1];r:=X[2];p:=X[3];y:=X[4];u:=X[5];v:=X[6];
 l:=perm(a->[a[1],a[2]+a[1],a[3]+a[2],a[4]+a[3],a[5],a[6]]);
 t:=perm(a->[a[1],a[2],a[3]+invert*a[2],a[4]+invert*a[2]+a[5],a[5],a[6]]);
 t:=t*(65,66,67,68);
 Assert(0,l^t=l^(1+2*invert) and Comm(Comm(Comm(x,l),l),l)=y);
 M:=Group(Concatenation(X,[l]));N:=Group(r,p,y,u,l,t);
 K:=G->CommutatorSubgroup(CommutatorSubgroup(DerivedSubgroup(G),G),G);
 lines:=List([x,v,x*v],b->ClosureGroup(N,b));
 values:=List(lines,G->Size(K(G)));
 Assert(0,values=[2,1,2] and K(M)=Group(y) and Size(K(N))=1);
 Print("plane [order, inversion bit, fourth terms] ",[Size(ClosureGroup(M,N)),invert,values],"\n");
end;;

# A central binary difference on T0; check the obstruction to a
# generator of the cyclic quotient being twice an exterior lift.
O4Cyclic:=function()
 local m,split,n,step,coords,perm,g,x,v,u,r,B,T,U,L,st;
 st:=[0,0];
 for m in [2..5] do for split in [0,1] do
  n:=2^(m+2-split);step:=2^(1-split);
  coords:=Cartesian([0..n-1],[0..1],[0..1]);
  perm:=f->PermList(List(coords,a->Position(coords,f(a[1],a[2],a[3]))));
  x:=perm(function(i,j,k) return [(i+1) mod n,j,k];end);
  v:=perm(function(i,j,k) return [i,1-j,k];end);
  u:=perm(function(i,j,k) return [i,j,1-k];end);
  g:=perm(function(i,j,k) return [(i*(1+2^m)) mod n,j,k];end);
  r:=x^step; B:=Group(x,u,v);T:=Group(r,u);U:=Group(r^(2^m),u);
  L:=ClosureGroup(Agemo(T,2,1),U);
  Assert(0,Index(T,U)=2^m and Centralizer(T,g)=L);
  Assert(0,Index(B,Centralizer(B,g^2))=step);
  Assert(0,IsSubgroup(L,Agemo(B,2,1))=(split=1));
  st[1+split]:=st[1+split]+1;
 od;od;
 Print("cyclic [rank-one square, trivial square] ",st,"\n");
end;;

# Dihedral operator, abelian square calculation, and central cosets in section 10.
O4Tops:=function()
 local coords,perm,T,g,h,w,G,st,sg,sh,d,e,m,n,np,nq,ab,k,
       s,tau,kap,a,y,z,st2,f,r,v,c,model,idx,profiles;
 coords:=Tuples([0,1],6);
 perm:=f->PermList(List(coords,a->Position(coords,List(f(a),z->z mod 2))));
 T:=List(IdentityMat(6),row->perm(a->a+row));
 g:=perm(a->[a[1],a[2],a[3],a[4]+a[2],a[5]+a[3],a[6]]);
 h:=perm(a->[a[1],a[2],a[3]+a[1],a[4],a[5],a[6]+a[4]]);
 w:=Comm(g,h);G:=Group(Concatenation(T,[g,h]));
 Assert(0,Size(Group(g,h))=8 and g^2=() and h^2=());
 Assert(0,Comm(T[1],w)=T[5] and Comm(T[2],w)=T[6]);
 Assert(0,CommutatorSubgroup(DerivedSubgroup(G),G)=Group(T[5],T[6]));
 st:=0;
 for ab in Tuples([0,1],6) do
  sg:=ab[1];sh:=ab[2];d:=ab[3];e:=ab[4];m:=ab[5];n:=ab[6];
  np:=sg*m+d*n;nq:=e*m+sh*n;k:=sg*sh+d*e;
  Assert(0,((np*sh+nq*d-k*m) mod 2)=0 and ((np*e+nq*sg-k*n) mod 2)=0);
  st:=st+1;
 od;
 st2:=0;
 for ab in Tuples([0,1],7) do
  s:=ab[1];tau:=ab[2];kap:=ab[3];d:=ab[4];e:=ab[5];m:=ab[6];n:=ab[7];
  if kap*s<>0 then continue;fi;
  a:=(tau+d)*m+(e+tau*s)*n;nq:=kap*m+d*n;
  y:=a*[d,kap]+nq*[e+s,tau+d];z:=[m+s*n,n];k:=d*(tau+d)+kap*e;
  Assert(0,ForAll(y-k*z,i->i mod 2=0));st2:=st2+1;
 od;
 # Domain coordinates x,w,c; range z,delta,epsilon. D_v has columns
 # 0,v,omega*v for an order-three operator omega on the first plane.
 model:=function(r,v,c)
  return perm(x->Concatenation(x{[1..3]},x{[4..6]}+x[1]*r+x[2]*v+x[3]*c));
 end;
 idx:=a->Index(Group(T),Centralizer(Group(T),a));
 profiles:=[];
 for r in [[1,0,0],[0,0,1]] do
  f:=model(r,[0,0,0],[1,0,1]);
  y:=[];
  for v in [[1,0,0],[0,1,0],[1,1,0]] do
   c:=model([0,0,0],v,[v[2],v[1]+v[2],0]);
   Assert(0,idx(c)=4 and idx(f)=4 and Comm(f,c)=());
   Add(y,idx(f*c));
  od;
  Add(profiles,y);
 od;
 Assert(0,profiles=[[4,8,8],[8,4,4]]);
 Print("index-eight [order, dihedral checks, abelian checks, fixed indices] ",
       [Size(G),st,st2,profiles],"\n");
end;;

# The last direction in section 10. The auxiliary d,e coordinates make
# both zeta and z occur in the third term on each side.
O4Last:=function(transvection)
 local coords,perm,T,g,h,t,M,N,K,values,target,lines;
 coords:=Tuples([0,1],9);
 perm:=f->PermList(List(coords,a->Position(coords,List(f(a),v->v mod 2))));
 T:=List(IdentityMat(9),row->perm(x->x+row));
 # x,b0,p,q,zeta,u,z,d,e
 g:=perm(a->[a[1],a[2],a[3],a[4]+a[1],a[5]+a[3]+a[9],a[6],a[7],a[8],a[9]+a[8]]);
 h:=perm(a->[a[1],a[2],a[3]+a[1],a[4],a[5]+a[4],a[6],a[7]+a[9],a[8],a[9]+a[8]]);
 t:=perm(a->[a[1],a[2],a[3]+transvection*(a[4]+a[2]),a[4],a[5],
             a[6]+(1-transvection)*a[2],a[7]+a[6],a[8],a[9]]);
 M:=Group(Concatenation(T,[g,h]));N:=Group(Concatenation(T{[3..9]},[g,h,t]));
 K:=Y->CommutatorSubgroup(DerivedSubgroup(Y),Y);
 target:=Group(T[5],T[7]);
 lines:=List([T[1],T[2],T[1]*T[2]],b->ClosureGroup(N,b));
 values:=List(lines,Y->Size(K(Y)));
 Assert(0,K(M)=target and K(N)=target and K(lines[2])=target);
 Print("last [transvection, third terms] ",[transvection,values],"\n");
end;;

# Exercise the fixed-group inequality for subgroups, not just single lifts.
O4Local:=function()
 local n,i,P,pol,m,H,B,Y,V,st,Ds,D,Z;
 st:=[0,0,0,0];
 for n in [8,16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   P:=SmallGroup(n,i);pol:=Polar4(P);m:=CD4(pol,P);
   H:=Sub4(pol,m.H);B:=Sub4(pol,m.K);
   if P=H then continue;fi;
   for Y in Filtered(AllSubgroups(P),A->IsSubgroup(A,H) and A<>H) do
    V:=Centralizer(B,Y);st[1]:=st[1]+1;
    Assert(0,Index(B,V)>=2*Index(Y,H));
    if Index(Y,H)>=4 then st[2]:=st[2]+1;fi;
   od;
   Ds:=List(EvTriples(P)[2],r->r[1]);
   for D in Ds do
    if ClosureGroup(B,D)<>P then continue;fi;
    Z:=Soc2(D);
    if Index(Z,Centralizer(Z,B))<>2 or
       m.m<>4*CD4(pol,D).m then continue;fi;
    st[3]:=st[3]+1;
    Assert(0,Centre(D)=ClosureGroup(Intersection(Centre(P),D),Z));
    if not IsElementaryAbelian(Centre(D)) then st[4]:=st[4]+1;fi;
   od;
  od;
 od;
 Print("local [fixed, index >=4, strict centres, non-elementary] ",st,"\n");
end;;
O4Actions(false);
O4Actions(true);
O4Fourth(0);
O4Fourth(1);
O4Cyclic();
O4Tops();
O4Last(0);
O4Last(1);
O4Local();
QUIT;
