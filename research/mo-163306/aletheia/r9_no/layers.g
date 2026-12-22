deep9:=true;;
Read("aletheia/r9_no/controls.g");;
R9:=function(Y)
 local F;
 F:=DerivedSubgroup(Y);
 return ClosureGroup(FrattiniSubgroup(F),CommutatorSubgroup(F,Y));
end;;
Plane9:=function(mode)
 local D,C,V,g,d,f,e,a,b,j,k,t,S,p,N,x,y,v,P,i,M,q,r,z,gens,tx,ty;
 if mode=2 then
   D:=AbelianGroup(IsPcGroup,[4,4,2,2,2]); g:=ShallowCopy(IndependentGeneratorsOfAbelianGroup(D));
   SortBy(g,a->-Order(a));
   d:=g[1]; f:=g[2]; a:=g[3]; b:=g[4]; j:=g[5]; k:=f^2; e:=d^2;
   q:=GroupHomomorphismByImages(D,D,g,[d*f,f*e,a*j,b,j]);
   C:=CyclicGroup(IsPcGroup,4);
 else
   D:=ElementaryAbelianGroup(IsPcGroup,128); g:=MinimalGeneratingSet(D);
   d:=g[1]; f:=g[2]; a:=g[3]; b:=g[4]; j:=g[5]; k:=g[6]; e:=g[7];
   q:=GroupHomomorphismByImages(D,D,g,[d*f,f*e,a*j,b*k,j,k,e]);
   C:=CyclicGroup(IsPcGroup,8);
 fi;
 t:=MinimalGeneratingSet(C)[1];
 S:=SemidirectProduct(C,GroupHomomorphismByImages(C,Group(q),[t],[q]),D);
 t:=Image(Embedding(S,1),t);
 g:=List([d,f,a,b,j,k,e],u->Image(Embedding(S,2),u));
 if mode=2 then N:=S;
 else
   p:=NaturalHomomorphismByNormalSubgroup(S,Group(t^4*g[7])); N:=Image(p);
   t:=Image(p,t); g:=List(g,u->Image(p,u));
 fi;
 d:=g[1]; f:=g[2]; a:=g[3]; b:=g[4]; j:=g[5]; k:=g[6]; e:=g[7];
 gens:=[d,t,a,b];
 if mode=2 then
   x:=GroupHomomorphismByImages(N,N,gens,[d*a,t,a,b*k]);
   y:=GroupHomomorphismByImages(N,N,gens,[d*b,t,a*k,b]);
 elif mode=3 then
   x:=GroupHomomorphismByImages(N,N,gens,[d*a,t,a,b*j]);
   y:=GroupHomomorphismByImages(N,N,gens,[d*b,t,a*j,b]);
 else
   x:=GroupHomomorphismByImages(N,N,gens,[d*a,t*b,a,b]);
   y:=GroupHomomorphismByImages(N,N,gens,[d*b,t*a*b,a,b]);
 fi;
 Assert(0,not fail in [x,y] and x*y=y*x and Order(x)=2 and Order(y)=2);
 V:=ElementaryAbelianGroup(IsPcGroup,4); v:=MinimalGeneratingSet(V);
 P:=SemidirectProduct(V,GroupHomomorphismByImages(V,Group(x,y),v,[x,y]),N);
 i:=Embedding(P,2); N:=Image(i); D:=Image(i,Group(g)); t:=Image(i,t);
 x:=Image(Embedding(P,1),v[1]); y:=Image(Embedding(P,1),v[2]);
 if mode=2 then M:=ClosureGroup(D,[x,y]); else M:=ClosureGroup(D,[x*t^2,y]); fi;
 return [P,M,N,[x,y,x*y]];
end;;
CheckLayers9:=function(data)
 local P,M,N,G,D,H,F,J,X,A,B,I,K,W,T,L,r,v,u,gs,img,Y,S,ls,a,h,cf,s,fac,z,j,e,rs,b;
 P:=data[1]; M:=data[2]; N:=data[3]; gs:=data[4]; G:=List(gs,g->ClosureGroup(N,g));
 D:=Intersection(M,N); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
 J:=Intersection(H,F); X:=DerivedSubgroup(P); A:=phi9(M); B:=phi9(N);
 K:=R9(N); W:=R9(M); T:=Intersection(A,F);
 Assert(0,AbelianInvariants(M)=[2,2,2,4] and AbelianInvariants(M)=AbelianInvariants(N));
 Assert(0,IsElementaryAbelian(D/F) and Intersection(B,D)=F and
          IsSubgroup(ClosureGroup(F,H),A) and IsSubgroup(F,phi9(D)));
 for v in [1..3] do
   u:=gs[v]; I:=DerivedSubgroup(G[v]); img:=List(GeneratorsOfGroup(N),n->Comm(n,u));
   Assert(0,I=ClosureGroup(F,img) and IsSubgroup(F,R9(G[v])));
   S:=ClosureGroup(K,CommutatorSubgroup(I,N));
   Assert(0,ClosureGroup(S,List(img,a->a^2))=R9(G[v]));
   Assert(0,ForAll(img,a->Comm(a,u)=a^(-2)));
 od;
 rs:=List(G,g->Index(R9(g),K));
 if X=D then
   Assert(0,Index(H,J)=2 and IsElementaryAbelian(D/H) and IsSubgroup(J,K));
   Assert(0,Number(G,g->IsSubgroup(J,R9(g)))=1);
   Assert(0,ForAll(G,g->Index(D,DerivedSubgroup(g))=2));
   Print("regular H,J,K: ",List([H,J,K],Size)," relative R: ",rs,"\n");
 else
   Assert(0,X=ClosureGroup(F,H) and IsElementaryAbelian(H/J) and Index(H,J)=4 and
            IsElementaryAbelian(F/J) and Index(F,J)=4 and IsSubgroup(J,W));
   Assert(0,Index(T,J)=2 and ClosureGroup(K,J)=T and IsSubgroup(T,K));
   Assert(0,Index(F,T)=2 and Index(A,H)=2 and IsSubgroup(T,phi9(D)));
   if Index(F,K)=4 and Index(DerivedSubgroup(G[1]),F)=2 then
     Assert(0,Length(Set(rs))=2);
   fi;
   if Size(K)=2 and Size(J)=4 then
     Assert(0,IsTrivial(Intersection(K,J)) and IsSubgroup(Centre(P),T) and
              IsElementaryAbelian(F) and IsElementaryAbelian(H));
     Assert(0,IsTrivial(CommutatorSubgroup(F,D)) and CommutatorSubgroup(F,M)=J);
     if Index(DerivedSubgroup(G[1]),F)=4 then
       Assert(0,IsTrivial(W));
     else
       Assert(0,Size(W)=2 and IsTrivial(DerivedSubgroup(D)));
       Assert(0,not IsSubgroup(W,CommutatorSubgroup(F,M)));
     fi;
   fi;
   Print("plane H,J,K,W: ",List([H,J,K,W],Size)," relative R: ",rs,"\n");
 fi;
end;;
if not IsBound(extra9) then
for k in [1..6] do
 if Runtime()-start9>80000 then Error("CPU cap at control ",k); fi;
 if k<=2 then data:=Build9(k); elif k=3 then data:=Regular9(); else data:=Plane9(k-2); fi;
 Run9(data); CheckLayers9(data);
od;
Print("IDs visited 0 (six explicit groups); CPU ms ",Runtime()-start9," layers complete\n");
QUIT_GAP(0);
fi;
