SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
BZ:=X->Omega(Centre(X),2,1);;
Model:=function(j)
 local v,q,g,c,act,phi,p,e,k,t,m1,m2,d,m,n,r,u,w,z,zs,vs,lines,x,rank1,vsig,count;
 v:=ElementaryAbelianGroup(32); g:=GeneratorsOfGroup(v);
 q:=AbelianGroup([8,2,2]); c:=GeneratorsOfGroup(q);
 act:=function(i,h)
  local y; y:=ShallowCopy(g); y[i]:=y[i]*g[h];
  return GroupHomomorphismByImages(v,v,g,y);
 end;
 phi:=GroupHomomorphismByImages(q,Group([act(4,j),act(5,1),act(5,2)]),c,[act(4,j),act(5,1),act(5,2)]);
 p:=SemidirectProduct(q,phi,v); e:=Embedding(p,1); k:=Embedding(p,2);
 t:=Image(e,c[1]); m1:=Image(e,c[2]); m2:=Image(e,c[3]);
 d:=ClosureGroup(Image(k),t^4); m:=ClosureGroup(ClosureGroup(d,m1),m2); n:=ClosureGroup(d,t);
 r:=BZ(p); u:=BZ(m); w:=BZ(n); vs:=[m1,m2,m1*m2];
 lines:=List(vs,x->ClosureGroup(n,x));
 Assert(0,Index(w,r)=2 and Index(u,r)=2 and IsSubset(d,w) and IsSubset(d,u));
 Assert(0,ForAll(lines,x->BZ(x)=r) and Centralizer(p,n)=Centre(n));
 Assert(0,ForAll(lines,x->Centralizer(w,x)=r) and Centralizer(u,t)=r);
 z:=Comm(Image(k,g[4]),t); zs:=List(vs,x->Comm(Image(k,g[5]),x));
 Assert(0,Size(Group(zs))=4 and Group(zs)=CommutatorSubgroup(w,m));
 Assert(0,Group(z)=CommutatorSubgroup(u,n) and Size(Group(z))=2);
 Assert(0,Centralizer(p,Image(k,g[5]))=n and Centralizer(p,Image(k,g[4]))=ClosureGroup(m,t^2));
 Assert(0,ForAll(vs,x->Order(x)=2 and not x in n));
 rank1:=function(h,x)
  return x^2=One(p) and Size(Subgroup(h,List(AsList(h),y->Comm(x,y))))=2;
 end;
 vsig:=List(lines,h->Number(AsList(ClosureGroup(u,w)),x->rank1(h,x)));
 count:=List(lines,h->Number(AsList(h),x->rank1(h,x)));
 Print("model order=",Size(p)," M,N exponents=",[Exponent(m),Exponent(n)]," z in Z=",z in zs," |R|=",Size(r)," UW rank1=",vsig," all rank1=",count,"\n");
end;;
Model(1); Model(3);
QUIT;
