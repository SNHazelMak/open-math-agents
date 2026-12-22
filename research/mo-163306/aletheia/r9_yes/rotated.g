# Q(v) is a t-orbit of central elements; the commutator is its norm.
Rotated9:=function(id,data,ui)
  local D,e,g,h,a,b,c,t,d,us,k,u,v,w,U,V,H,s,r,q,J,T,Z,x,y,z,A,act,L,i,j,rels,R,f,P,base,M,N,cy,G,gen,phi;
  D:=SmallGroup(256,id); e:=AsList(D); g:=MinimalGeneratingSet(D);
  h:=l->GroupHomomorphismByImages(D,D,g,e{l});
  a:=h(data[1]); b:=h(data[2]); t:=h(data[3]); d:=e[data[4]]; c:=b^t;
  if Order(t)<>3 or Order(b)<>2 or b*c<>c^t or a*t<>t*a or a*b<>b*a or
    not ForAll([a,b,t],m->Image(m,d)=d) or not ForAll(g,x->Image(a^4,x)=x^d) then Error("action"); fi;
  u:=e[ui]; v:=Image(t,u); w:=Image(t,v); k:=u*v*w;
  if not ForAll([u,v,w],x->x in Centre(D) and Order(x)<=2 and ForAll([a,b,c],m->Image(m,x)=x)) then Error("orbit"); fi;
  U:=CyclicGroup(IsPcGroup,4); V:=QuaternionGroup(IsPcGroup,8);
  H:=DirectProduct(U,U,V); q:=MinimalGeneratingSet(V);
  s:=Image(Embedding(H,1),MinimalGeneratingSet(U)[1])*Image(Embedding(H,3),q[1]);
  r:=Image(Embedding(H,2),MinimalGeneratingSet(U)[1])*Image(Embedding(H,3),q[2]);
  J:=Subgroup(H,[s,r]);
  if Size(J)<>32 then Error("cover"); fi;
  Z:=CyclicGroup(IsPcGroup,4*Order(d)); T:=DirectProduct(Z,J);
  z:=Image(Embedding(T,1),MinimalGeneratingSet(Z)[1]);
  x:=Image(Embedding(T,2),s); y:=Image(Embedding(T,2),r);
  A:=AutomorphismGroup(D); act:=GroupHomomorphismByImages(T,A,[z,x,y],[a,b,c]);
  if act=fail then Error("action map"); fi;
  L:=SemidirectProduct(T,act,D); i:=Embedding(L,1); j:=Embedding(L,2);
  x:=Image(i,x); y:=Image(i,y); z:=Image(i,z);
  rels:=[z^4*Image(j,d)^-1,x^2*Image(j,u),y^2*Image(j,v),Comm(x,y)*Image(j,k)];
  R:=Subgroup(L,rels);
  if Size(R)<>8*Order(d) or not IsSubset(Centre(L),R) then Error("relations"); fi;
  f:=NaturalHomomorphismByNormalSubgroup(L,R);
  if not IsPcGroup(Image(f)) then f:=CompositionMapping(IsomorphismPcGroup(Image(f)),f); fi;
  P:=Image(f); base:=Image(f,Image(j)); x:=Image(f,x); y:=Image(f,y); z:=Image(f,z);
  N:=ClosureGroup(base,z); M:=ClosureGroup(base,[x*z^2,y]);
  if Size(P)<>4096 or Intersection(M,N)<>base or not IsNormal(P,M) or not IsNormal(P,N) or
    AbelianInvariants(P/M)<>[4] or AbelianInvariants(P/N)<>[2,2] then Error("kernels"); fi;
  phi:=r->Image(f,Image(j,r));
  cy:=GroupHomomorphismByImages(P,P,Concatenation(List(g,phi),[x,y,z]),
       Concatenation(List(g,l->phi(Image(t,l))),[y,x*y,z]));
  if cy=fail or not IsBijective(cy) or Image(cy,N)<>N or Image(cy,ClosureGroup(N,x))<>ClosureGroup(N,y) then Error("cycle"); fi;
  return [P,M,N,base];
end;;
