extra9:=true;;
Read("aletheia/r9_no/layers.g");;
Tensor9:=function()
 local v,p,k,s,n,B,i,l,w,ps,choices,q,r,m;
 l:=[[1,0],[0,1],[1,1]]*Z(2);
 for m in [1,2,3] do
   w:=Tuples([0,1]*Z(2),m); n:=0; s:=0;
   for p in Tuples(w,2) do
     if Runtime()-start9>55000 then Error("CPU cap in tensor"); fi;
     ps:=[p[1],p[2],p[1]+p[2]];
     for k in Tuples([0,1],3) do
       n:=n+1;
       B:=List([1..3],i->TransposedMat([l[i]])*[k[i]*ps[i]]);
       if IsZero(Sum(B)) then
         s:=s+1; Assert(0,ForAll(B,IsZero));
       fi;
       for q in w do
         Assert(0,ForAll([1..3],i->k[i]*(q+ps[i]+k[i]*q)=k[i]*ps[i]));
       od;
     od;
   od;
   Print("tensor target dimension ",m," choices ",n," with zero sum ",s,"\n");
 od;
end;;
Uniform9:=function(data)
 local P,M,N,G,F,H,T,X,D,C,A,t,d,f,gs,ls,z,x,y,q,a,b,h,u,w,v,k,rs,c;
 P:=data[1]; M:=data[2]; N:=data[3]; gs:=data[4];
 F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P);
 D:=Intersection(M,N); T:=Intersection(phi9(M),F); A:=ClosureGroup(H,T);
 Assert(0,IsSubgroup(Centre(P),T) and IsElementaryAbelian(T));
 t:=First(Elements(N),g->not g^2 in D); d:=First(Elements(D),g->not g in X); f:=Comm(d,t);
 Assert(0,Comm(f,d)=f^(-2));
 ls:=List(gs,g->First(Elements(M),u->g*u in N and Comm(t,u) in A));
 ls[3]:=ls[1]*ls[2];
 rs:=[];
 for v in [1..3] do
   x:=ls[v]; w:=0;
   for u in Filtered(Elements(P),g->g^2=One(P) and g*x in N) do
     k:=0; if not Comm(t,u) in A then k:=1; fi;
     h:=Comm(t,u)*f^(-k);
     Assert(0,Comm(d,u) in A and h in A and Comm(Comm(d,u),u)=One(P));
     Assert(0,Comm(h,x)=Comm(f,x)^k and Comm(f,u)=Comm(f,x)*Comm(f,d)^k);
     w:=w+1;
   od;
   Add(rs,w);
 od;
 Assert(0,IsTrivial(CommutatorSubgroup(H,M)));
 Print("uniform control: tested exterior lifts ",rs,"\n");
end;;
RegularDeep9:=function()
 local D,g,a,b,h,z,f,j,q,C,c,t,N,x,y,V,v,P,i,M,G,K,F,H,J,S,U,form,L,w;
 D:=DirectProduct(DihedralGroup(IsPcGroup,8),ElementaryAbelianGroup(IsPcGroup,8));
 a:=First(Elements(D),u->Order(u)=2 and not u in Centre(D));
 b:=First(Elements(D),u->Order(u)=2 and not Comm(a,u)=One(D));
 z:=Comm(a,b); g:=MinimalGeneratingSet(Image(Embedding(D,2)));
 h:=g[1]; f:=g[2]; j:=g[3];
 Assert(0,Size(Group(a,b,h,f,j))=64);
 q:=GroupHomomorphismByImages(D,D,[a,b,h,f,j],[a*f,b*j,h*z,f,j]);
 C:=CyclicGroup(IsPcGroup,4); c:=MinimalGeneratingSet(C)[1];
 N:=SemidirectProduct(C,GroupHomomorphismByImages(C,Group(q),[c],[q]),D);
 t:=Image(Embedding(N,1),c);
 g:=List([a,b,h,z],u->Image(Embedding(N,2),u));
 a:=g[1]; b:=g[2]; h:=g[3]; z:=g[4];
 D:=Image(Embedding(N,2));
 x:=GroupHomomorphismByImages(N,N,[a,b,h,t],[a,b*h,h,t*a]);
 y:=GroupHomomorphismByImages(N,N,[a,b,h,t],[a*h*z,b,h,t*b]);
 Assert(0,not fail in [x,y] and x*y=y*x and Order(x)=2 and Order(y)=2);
 V:=ElementaryAbelianGroup(IsPcGroup,4); v:=MinimalGeneratingSet(V);
 P:=SemidirectProduct(V,GroupHomomorphismByImages(V,Group(x,y),v,[x,y]),N);
 i:=Embedding(P,2); N:=Image(i); D:=Image(i,D); t:=Image(i,t);
 x:=Image(Embedding(P,1),v[1]); y:=Image(Embedding(P,1),v[2]);
 M:=ClosureGroup(D,[x,y*t^2]); Run9([P,M,N,[x,y,x*y]]);
 G:=List([x,y,x*y],u->ClosureGroup(N,u)); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
 J:=Intersection(H,F); K:=R9(N); S:=List(G,R9);
 Assert(0,AbelianInvariants(M)=AbelianInvariants(N) and Size(F)=8 and Size(H)=8 and Size(J)=4);
 Assert(0,D=DerivedSubgroup(P) and IsElementaryAbelian(D/H) and IsSubgroup(J,phi9(D)));
 Assert(0,Size(K)=1 and K=R9(M) and IsSubgroup(Centre(P),F));
 Assert(0,Length(Set(S))=3 and ForAll(S,s->Index(F,s)=2) and ClosureGroup(S[1],S[2])=F);
 Assert(0,Number(S,s->s=J)=1);
 Print("regular central control: H F J K ",List([H,F,J,K],Size)," three distinct R orders ",List(S,Size),"\n");
end;;
Last9:=function()
 local F,K,i,H,S,n,c,x,y;
 n:=0; c:=0;
 for i in [1..NrSmallGroups(16)] do
   if Runtime()-start9>70000 then Error("CPU cap in last layer"); fi;
   F:=SmallGroup(16,i); n:=n+1; K:=phi9(F);
   if Size(K)<>2 then continue; fi;
   for S in Combinations(MaximalSubgroups(F),3) do
     c:=c+1;
     Assert(0,ClosureGroup(S[1],S[2])=F and ForAny(S,s->phi9(s)=K or not IsSubgroup(Centre(F),s)));
   od;
 od;
 Print("IDs visited ",n," triples of distinct maxima ",c,"\n");
end;;
Tensor9();
Uniform9(Plane9(1));
RegularDeep9();
Last9();
Print("CPU ms ",Runtime()-start9," extra complete\n");
QUIT;
