# GAP 4.16.1. Local models and finite checks only; no model is a witness.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
FLCom:=CommutatorSubgroup;;
FLPhi:=FrattiniSubgroup;;
FLO:=G->Subgroup(G,Filtered(AsList(G),x->Order(x)=2));;
FLGam3:=G->FLCom(DerivedSubgroup(G),G);;
FLGam4:=G->FLCom(FLGam3(G),G);;
FLCheckTime:=Runtime();;

# Sections 1, 2 and 4: check adjoining, fixed-point and intersection
# identities inside small groups with abelian normal supplements.
FLSmall:=function()
 local st,n,i,G,N,B,J,b,T,R,d,U,K,P,Q,T0,H,W,S;
 st:=[0,0,0,0,0,0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 7<>0 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   for N in MaximalSubgroups(G) do
    for B in Filtered(NormalSubgroups(G),A->IsAbelian(A) and not IsSubgroup(N,A)) do
     T:=Intersection(N,B);b:=First(GeneratorsOfGroup(B),x->not x in N);
     P:=FLCom(B,N);Q:=FLCom(P,N);
     Assert(0,FLGam3(G)=ClosureGroup(FLGam3(N),Q));
     Assert(0,FLGam4(G)=ClosureGroup(FLGam4(N),FLCom(Q,N)));
     st[1]:=st[1]+1;
     if Size(Q)>1 then st[2]:=st[2]+1;fi;
     H:=Centralizer(G,B);U:=Intersection(B,Centre(G));
     for J in NormalSubgroups(G) do
      if not IsSubgroup(N,J) or Index(N,J)<>4 then continue;fi;
      T0:=Intersection(B,J);
      if not IsSubgroup(T0,Group(b^2)) or not IsSubgroup(J,FLPhi(N)) then continue;fi;
      R:=Centralizer(N,b);
      if Index(N,ClosureGroup(R,J))>2 then continue;fi;
      st[3]:=st[3]+1;
      W:=FLCom(B,N);
      Assert(0,IsSubgroup(ClosureGroup(FLPhi(N),T0),Intersection(FLPhi(G),J)));
      Assert(0,IsSubgroup(ClosureGroup(DerivedSubgroup(N),T0),Intersection(DerivedSubgroup(G),J)));
      if not IsSubgroup(J,W) then st[4]:=st[4]+1;fi;
      K:=FLCom(FLCom(J,N),N);
      if IsSubgroup(K,FLCom(FLCom(B,J),N)) and IsSubgroup(K,FLCom(FLCom(B,N),J)) then
       st[5]:=st[5]+1;
       Assert(0,FLCom(FLCom(J,G),G)=K);
       if Size(K)>1 then st[6]:=st[6]+1;fi;
      fi;
      S:=FLCom(J,N);d:=FLCom(J,B);
      if IsElementaryAbelian(d) and IsSubgroup(Centralizer(J,d),S) then
       st[7]:=st[7]+1;
       Assert(0,FLPhi(FLCom(J,G))=FLPhi(S));
       if not IsSubgroup(S,d) then st[8]:=st[8]+1;fi;
      fi;
      if IsSubgroup(Centralizer(J,d),J) then
       st[9]:=st[9]+1;
       Assert(0,FLCom(FLCom(J,G),J)=FLCom(S,J));
       if Size(FLCom(S,J))>1 then st[10]:=st[10]+1;fi;
      fi;
     od;
    od;
   od;
   if Runtime()-FLCheckTime>240000 then
    Print("small cap reached at ",[n,i]," counts ",st,"\n"); return;
   fi;
  od;
  Print("small through ",n," ",st,"\n");
 od;
end;;

# Section 2: add a fresh coordinate a in T/T0, with t moving b0 by a.
FLFourth:=function(inv)
 local coords,perm,X,x,v,r,p,y,u,a,g,t,M,N,lines,values;
 coords:=Tuples([0,1],7);
 perm:=f->PermList(List(coords,b->Position(coords,List(f(b),z->z mod 2))));
 X:=List(IdentityMat(7),row->perm(b->b+row));
 x:=X[1];r:=X[2];p:=X[3];y:=X[4];u:=X[5];v:=X[6];a:=X[7];
 g:=perm(b->[b[1],b[2]+b[1],b[3]+b[2],b[4]+b[3],b[5],b[6],b[7]]);
 t:=perm(b->[b[1],b[2],b[3]+inv*b[2],b[4]+inv*b[2]+b[5],b[5],b[6],b[7]+b[6]]);
 t:=t*(129,130,131,132);
 Assert(0,g^t=g^(1+2*inv) and Comm(Comm(Comm(x,g),g),g)=y and Comm(v,t)=a);
 M:=Group(Concatenation(X,[g]));N:=Group(r,p,y,u,g,a,t);
 lines:=List([x,v,x*v],b->ClosureGroup(N,b));
 values:=List(lines,G->Size(FLGam4(G)));
 Assert(0,values=[2,1,2] and FLGam4(M)=Group(y) and Size(FLGam4(N))=1);
 Print("moving plane [inversion, fourth terms] ",[inv,values],"\n");
end;;

# Section 3.1: all four vectors of (3) lie in dimension at most four.
FLBits:=function()
 local esp,zero,y,d,v,eps,ok,st,u,t,a,c,e,x,h,j,k,l;
 esp:=Tuples([0,1],4);zero:=esp[1];y:=esp[2];
 ok:={a,b}->(a=zero and b=zero) or (a<>zero and b<>zero and a<>b);
 st:=[0,0,0];
 for d in esp{[2..16]} do for v in esp do for eps in esp do
  for u in Tuples([0,1],4) do
   t:=u[1];a:=u[2];c:=u[3];e:=u[4];st[1]:=st[1]+1;
   if (a*v+t*(y+d)) mod 2<>zero or (c*v+e*y+t*eps) mod 2<>zero then continue;fi;
   st[2]:=st[2]+1;
   x:=(a*y+t*eps+e*d) mod 2;
   h:=(y+eps) mod 2;j:=(c*y+(e+t)*eps) mod 2;
   if not ok(d,x) or not ok(h,j) or not ok((h+d) mod 2,(j+x) mod 2) then continue;fi;
   st[3]:=st[3]+1;
   Assert(0,t=0 and a=1 and v=zero and e=0 and d<>y and eps=(y+c*d) mod 2);
  od;
 od;od;od;
 Print("rank test [raw, doubles, allowed] ",st,"\n");
end;;

# Section 3.3: the Q' recovery rule on central, dependent and independent
# extra commutators, using a coordinate character for noncentrality on C^2.
FLRecover:=function(mode)
 local Q,N,g,h,t,b,a,d,G,y,good,comm,X;
 g:=(1,2,3,4)*(1,3);h:=(1,3);a:=Comm(g,h);
 if mode=0 then t:=(5,6);b:=(7,8);
 elif mode=1 then
  # commuting D8 factors modulo their identified centres
  Q:=DirectProduct(DihedralGroup(8),DihedralGroup(8));
  X:=NaturalHomomorphismByNormalSubgroup(Q,Group(Product(GeneratorsOfGroup(Centre(Q)))));
  # Use explicit involutions in the two factors.
  y:=List([1,2],i->Filtered(AsList(Image(Embedding(Q,i))),x->Order(x)=2 and not x in Centre(Q)));
  g:=Image(X,y[1][1]);h:=Image(X,First(y[1],x->Comm(x,y[1][1])<>One(Q)));
  t:=Image(X,y[2][1]);b:=Image(X,First(y[2],x->Comm(x,y[2][1])<>One(Q)));
  a:=Comm(g,h);
 else t:=(5,6,7,8)*(5,7);b:=(5,7);fi;
 G:=Group(g,h,t,b);N:=Group(g,h,t,Comm(t,b));
 Assert(0,Index(G,N)=2 and Size(DerivedSubgroup(N))=2 and Order(g)=2);
 X:=Group(h,t,b,a,Comm(t,b));
 Assert(0,Index(G,X)=2);
 comm:=x->FLCom(Group(x),G);
 good:=Filtered(AsList(G),x->not x in X and Size(comm(x))=2);
 Assert(0,Length(good)>0 and ForAll(good,x->comm(x)=DerivedSubgroup(N)));
 Print("recovery [mode, order, good] ",[mode,Size(G),Length(good)],"\n");
end;;

# Section 4.2: s0=1, independent characters. Model B=C8 x C4 x C2
# with independent x,v and p=2v, q=2x, zeta=4x. The coordinates for
# b(l,r) are (r,l+r); g adds l*q and h adds (l+r)p+r*q.
FLWeak:=function()
 local coords,perm,x,v,p,q,y,g,h,U,J,lines,vals,invs;
 coords:=Cartesian([0..7],[0..3],[0,1]);
 perm:=f->PermList(List(coords,b->Position(coords,f(b))));
 x:=perm(b->[(b[1]+1) mod 8,b[2],b[3]]);
 v:=perm(b->[b[1],(b[2]+1) mod 4,b[3]]);
 p:=v^2;q:=x^2;y:=x^4;
 g:=perm(b->[(3*b[1]+2*b[2]) mod 8,b[2],b[3]]);
 h:=perm(b->[(3*b[1]) mod 8,3*b[2] mod 4,b[3]]);
 Assert(0,g^2=() and h^2=() and Comm(g,h)=());
 Assert(0,Comm(p,g)=y and Comm(q,g)=y and Comm(p,h)=() and Comm(q,h)=y);
 J:=Group(p,q,g,h);
 lines:=List([x*v,v,x],b->ClosureGroup(J,b));
 vals:=List(lines,G->Size(FLPhi(FLCom(G,J))));
 invs:=List(lines,G->Size(FLCom(FLO(FLCom(G,J)),J)));
 Assert(0,vals=[2,2,2] and invs=[1,2,1]);
 Print("weak direction [squares, involution commutators] ",[vals,invs],"\n");
end;;
FLBits();
FLFourth(0);
FLFourth(1);
FLWeak();
FLRecover(0);
FLRecover(1);
FLRecover(2);
FLSmall();
Print("done, GAP CPU ms ",Runtime()-FLCheckTime,"\n");
QUIT;
