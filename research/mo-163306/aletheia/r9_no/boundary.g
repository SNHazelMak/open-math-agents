deep9:=true;;
Read("aletheia/r9_no/controls.g");;
BoundR9:=function(Y)
 local F;
 F:=DerivedSubgroup(Y);
 return ClosureGroup(FrattiniSubgroup(F),CommutatorSubgroup(F,Y));
end;;
BuildBoundary9:=function(mode)
 local D,g,a,b,h,z,f,j,q,C,c,t,N,x,y,V,v,P,i,M,G,K,F,H,J,S,U,w,k,l,B,A,Q,W,L,Z,
       gens,gensX,gensY,dimg,diag,gg,u,aa,n,hh,ff,gs,mv,rs,km;
 n:=4; if mode<>1 then n:=5; fi;
 if mode=4 then n:=6; fi;
 D:=DirectProduct(DihedralGroup(IsPcGroup,8),ElementaryAbelianGroup(IsPcGroup,2^n));
 a:=First(Elements(D),u->Order(u)=2 and not u in Centre(D));
 b:=First(Elements(D),u->Order(u)=2 and not Comm(a,u)=One(D));
 w:=Comm(a,b); g:=MinimalGeneratingSet(Image(Embedding(D,2)));
 h:=g[1]; f:=g[2]; j:=g[3]; z:=g[4]; l:=One(D); k:=w*z;
 if mode=2 then k:=g[5]; elif mode=3 then l:=g[5]; elif mode=4 then k:=g[5]; l:=g[6]; fi;
 gens:=Concatenation([a,b],g);
 dimg:=Concatenation([a*f,b*j,h*k,f*z,j*l],g{[4..n]});
 q:=GroupHomomorphismByImages(D,D,gens,dimg);
 C:=CyclicGroup(IsPcGroup,4); c:=MinimalGeneratingSet(C)[1];
 N:=SemidirectProduct(C,GroupHomomorphismByImages(C,Group(q),[c],[q]),D);
 t:=Image(Embedding(N,1),c);
 g:=List([a,b,h,w],u->Image(Embedding(N,2),u));
 a:=g[1]; b:=g[2]; h:=g[3]; w:=g[4]; D:=Image(Embedding(N,2));
 x:=GroupHomomorphismByImages(N,N,[a,b,h,t],[a,b*h,h,t*a]);
 y:=GroupHomomorphismByImages(N,N,[a,b,h,t],[a*h*w,b,h,t*b]);
 Assert(0,not fail in [x,y] and x*y=y*x and Order(x)=2 and Order(y)=2);
 V:=ElementaryAbelianGroup(IsPcGroup,4); v:=MinimalGeneratingSet(V);
 P:=SemidirectProduct(V,GroupHomomorphismByImages(V,Group(x,y),v,[x,y]),N);
 i:=Embedding(P,2); N:=Image(i); D:=Image(i,D); t:=Image(i,t);
 x:=Image(Embedding(P,1),v[1]); y:=Image(Embedding(P,1),v[2]);
 gs:=[x,y,x*y]; M:=ClosureGroup(D,[x,y*t^2]);
 if IsBound(revision9) then return [P,M,N,gs,t,Image(i,h)]; fi;
 Run9([P,M,N,gs]);
 G:=List(gs,u->ClosureGroup(N,u)); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
 J:=Intersection(H,F); K:=BoundR9(N); km:=BoundR9(M); S:=List(G,BoundR9);
 Assert(0,AbelianInvariants(M)=AbelianInvariants(N) and IsElementaryAbelian(F) and IsElementaryAbelian(H));
 Assert(0,D=DerivedSubgroup(P) and IsElementaryAbelian(D/H) and IsSubgroup(J,phi9(D)));
 Assert(0,Length(Set(S))=3 and ForAll(S,s->Index(F,s)=2) and ClosureGroup(S[1],S[2])=F);
 Assert(0,Number(S,s->s=J)=1);
 Z:=ClosureGroup(K,km);
 Assert(0,IsSubgroup(Centre(P),Z) and IsSubgroup(Z,CommutatorSubgroup(F,P)));
 aa:=List(gs,u->Comm(t,u)); ff:=List(aa,u->Comm(u,t));
 hh:=Image(i,h); w:=Comm(aa[1],aa[2]); k:=Comm(hh,t);
 Assert(0,w in Centre(P) and k in Centre(P) and Comm(hh,t^2)=One(P));
 Assert(0,IsTrivial(CommutatorSubgroup(F,D)) and hh in H and not hh in J);
 W:=List([1..3],u->CommutatorSubgroup(S[u],G[u]));
 for u in [1..3] do
    Assert(0,aa[u]^2 in ClosureGroup(K,w) and IsOne(Comm(hh,aa[u])));
    Assert(0,Comm(ff[u],gs[u])=One(P) and W[u]=Group(Comm(ff[u],t)));
    Assert(0,S[u]=ClosureGroup(K,[w,k,ff[u]]));
 od;
 Assert(0,Comm(ff[1],y)=Comm(ff[2],x) and Index(F,K) in [8,16]);
 if mode=1 then Assert(0,K=km and Size(K)=2 and Length(Set(W,Size))=2);
 elif mode=2 then Assert(0,K<>km and Size(K)=2 and Length(Set(W,Size))=2);
 else Assert(0,Size(K)=4 and Size(km)=2); fi;
 Print("control ",mode," F H K K_M ",List([F,H,K,km],Size)," m ",LogInt(Index(F,K),2),
       " R orders ",List(S,Size)," next layers ",List(W,Size),"\n");
end;;
if not IsBound(revision9) then
for k in [1..3] do
 if Runtime()-start9>100000 then Error("CPU cap at control ",k); fi;
 BuildBoundary9(k);
od;
Print("IDs visited 0 (constructed groups); CPU ms ",Runtime()-start9," boundary complete\n");
QUIT_GAP(0);
fi;
