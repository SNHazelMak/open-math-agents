# Referee: independent affine-matrix models of the two Jordan-block countercontrols.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# J3 on row vectors: e1->e1+e2, e2->e2+e3, e3->e3.  J2: e1->e1+e2.
J3:=Z(2)^0*[[1,1,0],[0,1,1],[0,0,1]];;
J2:=Z(2)^0*[[1,1],[0,1]];;
# Build affine group on V = sum of blocks; acts: list of generator actions, each a list of block matrices.
Affine:=function(blocks,acts)
 local n,dim,mk,gens,i,tr,pos,b,m;
 n:=Sum(blocks); dim:=n+1;
 mk:=function(bl)
  local m,p,k;
  m:=IdentityMat(dim,GF(2)); p:=0;
  for k in [1..Length(bl)] do
   m{[p+1..p+Length(bl[k])]}{[p+1..p+Length(bl[k])]}:=bl[k]; p:=p+Length(bl[k]);
  od;
  return m;
 end;
 gens:=List(acts,mk);
 tr:=[];
 for i in [1..n] do m:=IdentityMat(dim,GF(2)); m[dim][i]:=Z(2)^0; Add(tr,m); od;
 return rec(acts:=gens,tr:=tr);
end;;
# Frame complements: all normal X >= D with P/X ~ C2^2, X cap M = D, XM = P
Frame:=function(P,M,N)
 local D,h,Q,cands;
 D:=Intersection(M,N); h:=NaturalHomomorphismByNormalSubgroup(P,D); Q:=Image(h);
 cands:=Filtered(NormalSubgroups(Q),x->Size(x)=4 and AbelianInvariants(Q/x)=[2,2] and Size(Intersection(x,Image(h,M)))=1);
 return rec(D:=D,X:=List(cands,x->PreImage(h,x)));
end;;
Report:=function(name,P,M,N)
 local fr,C,G,Np;
 Print("== ",name," |P|=",Size(P)," |M|=",Size(M)," |N|=",Size(N),"\n");
 Print(" normal ",IsNormal(P,M)," ",IsNormal(P,N)," P/M ",AbelianInvariants(P/M)," P/N ",AbelianInvariants(P/N),
   " MN=P ",ClosureGroup(M,N)=P," |P:D| ",Size(P)/Size(Intersection(M,N)),"\n");
 fr:=Frame(P,M,N); Print(" #frame ",Length(fr.X)," N in frame ",N in fr.X,"\n");
 C:=Filtered(fr.X,x->x<>N);
 G:=List(C,x->ClosureGroup(N,x));
 Print(" derived |M|,|N|,C: ",Size(DerivedSubgroup(M))," ",Size(DerivedSubgroup(N))," ",List(C,x->Size(DerivedSubgroup(x))),"\n");
 Print(" G derived ",List(G,x->Size(DerivedSubgroup(x)))," G abinv ",List(G,AbelianInvariants),"\n");
 return rec(D:=fr.D,C:=C,G:=G);
end;;

# ---- Frame control (order 8192) ----
a:=Affine([3,3,2],[[J3,J3^0,J2^0],[J3^0,J3,J2^0],[J3^0,J3^0,J2]]);; # t, x, y
t:=a.acts[1];; x:=a.acts[2];; y:=a.acts[3];; V:=a.tr;;
P:=Group(Concatenation([t,x,y],V));; iso:=IsomorphismPcGroup(P);; Pp:=Image(iso);;
M:=Image(iso,Group(Concatenation([x,y],V)));; N:=Image(iso,Group(Concatenation([t,x^2],V)));;
r:=Report("frame",Pp,M,N);;
Vi:=List(V,v->Image(iso,v));; im:=g->Image(iso,g);;
f:=GroupHomomorphismByImages(M,N,Concatenation([im(x),im(y)],Vi),Concatenation([im(t),im(x^2)],Vi{[7,8,5]},Vi{[1,2,3]},Vi{[4,6]}));;
Print(" explicit M->N iso ",f<>fail and IsBijective(f)," rank(P) ",Length(AbelianInvariants(Pp))," Omega1Z M,N,C ",List(Concatenation([M,N],r.C),z->Size(Omega(Centre(z),2,1))),"\n");

# ---- Isolation control (order 2^17) ----
rows:=[[0,2,2],[1,0,0],[1,1,2],[2,1,0]];; # exponents of (x,t,y)
a:=Affine([3,3,3,3],List([1..3],j->List(rows,rw->J3^rw[j])));;
x:=a.acts[1];; t:=a.acts[2];; y:=a.acts[3];; V:=a.tr;;
P:=Group(Concatenation([x,t,y],V));; iso:=IsomorphismPcGroup(P);; Pp:=Image(iso);;
im:=g->Image(iso,g);;
M:=Image(iso,Group(Concatenation([x,y],V)));; N:=Image(iso,Group(Concatenation([t,x^2],V)));;
r:=Report("isolation",Pp,M,N);;
Vi:=List(V,im);;
blk:=i->Vi{[3*i-2..3*i]};;
Map:=function(H,K,src,dst,perm)
 local f;
 f:=GroupHomomorphismByImages(H,K,Concatenation(List(src,im),Vi),Concatenation(List(dst,im),Concatenation(List(perm,blk))));
 return f<>fail and IsBijective(f);
end;;
Cx:=Image(iso,Group(Concatenation([t*x,x^2],V)));; Cy:=Image(iso,Group(Concatenation([t*y,x^2],V)));; Cxy:=Image(iso,Group(Concatenation([t*x*y,x^2],V)));;
Gx:=ClosureGroup(N,im(x));; Gy:=ClosureGroup(N,im(y));; Gxy:=ClosureGroup(N,im(x*y));;
Print(" Cx,Cy,Cxy in frame ",List([Cx,Cy,Cxy],c->c in r.C),"\n");
Print(" M->N ",Map(M,N,[x,y],[t,x^2],[2,4,3,1]),"\n");
Print(" M->Cx ",Map(M,Cx,[x,y],[(x*t)^3*x^2,x^2],[3,4,2,1]),"\n");
Print(" Gx->Gxy ",Map(Gx,Gxy,[x,t],[x*y*t^3,t],[1,2,4,3]),"\n");
Print(" derived M N Cx Cy Cxy Gx Gy Gxy ",List([M,N,Cx,Cy,Cxy,Gx,Gy,Gxy],z->Size(DerivedSubgroup(z))),"\n");
Print(" Omega1Z orders ",List([M,N,Cx,Cy,Cxy,Gx,Gy,Gxy],z->Size(Omega(Centre(z),2,1))),"\n");
Print(" rank(P) ",Length(AbelianInvariants(Pp)),"\n");
QUIT;
