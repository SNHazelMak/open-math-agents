controls9:=true;;
Read("aletheia/r9_no/ranks.g");;
Build9:=function(k)
 local D,C,a,g,d,f,h,j,e,t,rel,S,p,N,l,x,y,v,V,P,i,M,G,s,b,m,q,z,T;
 D:=ElementaryAbelianGroup(IsPcGroup,32);
 g:=MinimalGeneratingSet(D); d:=g[1]; f:=g[2]; e:=g[3]; h:=g[4]; j:=g[5];
 C:=CyclicGroup(IsPcGroup,8); t:=MinimalGeneratingSet(C)[1];
 a:=GroupHomomorphismByImages(D,D,g,[d*f,f*e,e,h,j]);
 S:=SemidirectProduct(C,GroupHomomorphismByImages(C,Group(a),[t],[a]),D);
 t:=Image(Embedding(S,1),t); g:=List(g,u->Image(Embedding(S,2),u));
 rel:=t^4*g[3];
 Assert(0,rel in Centre(S) and Order(rel)=2);
 p:=NaturalHomomorphismByNormalSubgroup(S,Group(rel)); N:=Image(p);
 t:=Image(p,t); g:=List(g,u->Image(p,u));
 d:=g[1]; f:=g[2]; e:=g[3]; h:=g[4]; j:=g[5];
 if k=1 then
   x:=GroupHomomorphismByImages(N,N,[d,t,h,j],[d*h,t,h,j]);
   y:=GroupHomomorphismByImages(N,N,[d,t,h,j],[d*j,t,h,j]);
 else
   x:=GroupHomomorphismByImages(N,N,[d,t,h,j],[d*h,t*j,h,j]);
   y:=GroupHomomorphismByImages(N,N,[d,t,h,j],[d*j,t*h*j,h,j]);
 fi;
 V:=ElementaryAbelianGroup(IsPcGroup,4); v:=MinimalGeneratingSet(V);
 P:=SemidirectProduct(V,GroupHomomorphismByImages(V,Group(x,y),v,[x,y]),N);
 i:=Embedding(P,2); N:=Image(i); D:=Image(i,Group(g)); t:=Image(i,t);
 x:=Image(Embedding(P,1),v[1]); y:=Image(Embedding(P,1),v[2]);
 M:=ClosureGroup(D,[x*t^2,y]);
 return [P,M,N,[x,y,x*y]];
end;;
Regular9:=function()
 local D,C,g,a,b,h,e,t,S,N,x,y,V,v,P,i,M;
 D:=ElementaryAbelianGroup(IsPcGroup,16); g:=MinimalGeneratingSet(D);
 C:=CyclicGroup(IsPcGroup,4); t:=MinimalGeneratingSet(C)[1];
 a:=GroupHomomorphismByImages(D,D,g,[g[1]*g[4],g[2],g[3],g[4]]);
 N:=SemidirectProduct(C,GroupHomomorphismByImages(C,Group(a),[t],[a]),D);
 t:=Image(Embedding(N,1),t); g:=List(g,u->Image(Embedding(N,2),u));
 a:=g[1]; b:=g[2]; h:=g[3]; e:=g[4];
 x:=GroupHomomorphismByImages(N,N,[a,b,h,t],[a,b*h,h,t*a]);
 y:=GroupHomomorphismByImages(N,N,[a,b,h,t],[a*h,b,h,t*b]);
 V:=ElementaryAbelianGroup(IsPcGroup,4); v:=MinimalGeneratingSet(V);
 P:=SemidirectProduct(V,GroupHomomorphismByImages(V,Group(x,y),v,[x,y]),N);
 i:=Embedding(P,2); N:=Image(i); D:=Image(i,Group(g)); t:=Image(i,t);
 x:=Image(Embedding(P,1),v[1]); y:=Image(Embedding(P,1),v[2]);
 M:=ClosureGroup(D,[x*t^2,y]);
 return [P,M,N,[x,y,x*y]];
end;;
Run9:=function(data)
 local P,M,N,G,s;
 P:=data[1]; M:=data[2]; N:=data[3]; G:=List(data[4],x->ClosureGroup(N,x));
 Assert(0,Index(P,M)=4 and IsNormal(P,M) and AbelianInvariants(P/M)=[4] and
          IsNormal(P,N) and AbelianInvariants(P/N)=[2,2] and ClosureGroup(M,N)=P);
 s:=List([1..15],a->0);
 Check9(P,M,N,G,s);
 Print("order ",Size(P)," ab ",List([M,N],AbelianInvariants)," rank ",List(G,RankPGroup),
       " derived ",List(G,g->Size(DerivedSubgroup(g)))," third ",List(G,g->Size(third9(g)))," ",s,"\n");
 Assert(0,s[15]=1);
end;;
if not IsBound(deep9) then
for k in [1,2,3] do
 if Runtime()-start9>45000 then Print("CPU cap before control ",k,"\n"); break; fi;
 if k=3 then Run9(Regular9()); else Run9(Build9(k)); fi;
od;
Print("IDs visited 0 (constructed groups); CPU ms ",Runtime()-start9," controls complete\n");
QUIT_GAP(0);
fi;
