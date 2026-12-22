SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
started8:=NanosecondsSinceEpoch();;
Pow8:=function(Y,n)
 return Subgroup(Y,List(Elements(Y),x->x^n));
end;;
Roots8:=function(Y,n)
 return Subgroup(Y,Filtered(Elements(Y),x->x^n=One(Y)));
end;;
Mark8:=function(P,M,N,G,e,s)
 local D,k,r,a,b,Y,B,X,W,V,T,H,F,z,us,u,i,g,gs,h,v,ds,tt,zz,c,cut;
 D:=Intersection(M,N); k:=e/2; s[1]:=s[1]+1;
 X:=DerivedSubgroup(P); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
 W:=CommutatorSubgroup(X,P);
 if e>=4 then s[2]:=s[2]+1; fi;
 if Size(W)>1 then s[3]:=s[3]+1; fi;
 r:=2*e;
 while r<Exponent(P) and ForAll(Elements(P),x->x in M or x^r<>One(P)) do r:=2*r; od;
 Y:=Roots8(P,r); Assert(0,ForAll(Elements(Y),x->x^r=One(P)));
 if Index(Y,Intersection(M,Y))=4 then
   s[4]:=s[4]+1; Assert(0,r=2*e);
   a:=First(Elements(Y),x->not x^2 in M); z:=a^2;
   Assert(0,z in N and not z in D and z^e=One(P));
   Assert(0,ForAll(Elements(P),d->Comm(z,d)^k=One(P) and (z*d)^e=d^e));
   B:=Roots8(D,e); T:=Roots8(N,e);
   if ForAll(Elements(N),x->x^2 in M or x^e<>One(P)) then
     s[5]:=s[5]+1;
     Assert(0,T=ClosureGroup(B,z) and Index(T,B)=2);
     gs:=Filtered(Elements(M),x->x^e=One(P));
     if Number(G,g->ForAny(gs,x->x in g and not x in N))>=2 then
       s[6]:=s[6]+1; Assert(0,Index(Roots8(M,e),B)>=4);
     fi;
   fi;
 fi;
 gs:=Filtered(Elements(P),x->not x in N and x^2 in M and x^k=One(P));
 if not ForAll(G,g->ForAny(gs,x->x in g)) then return; fi;
 s[7]:=s[7]+1;
 tt:=First(GeneratorsOfGroup(N),x->not x^2 in M);
 us:=[];
 for Y in G do
   g:=First(gs,x->x in Y);
   if g in M then u:=g; else u:=g*tt^2; fi;
   Add(us,u);
   Assert(0,u in M and not u in N and u^k in Centre(P));
 od;
 if e>=4 and Exponent(W)<=e/4 then
   s[8]:=s[8]+1;
   Assert(0,ForAll(us,u->ForAll(GeneratorsOfGroup(P),z->Comm(u,z)^k=One(P))));
   Assert(0,Pow8(H,k)=Pow8(DerivedSubgroup(D),k));
   if Size(Pow8(H,k))=Size(Pow8(F,k)) then
     Assert(0,Pow8(H,k)=Pow8(F,k) and Pow8(F,k)=Pow8(X,k));
   fi;
 fi;
end;;
BatchP8:=function(n,ids)
 local i,s,j,P,X,W,e,k,a,b,c,x,y,tt,ms,tr,M,gens,S;
 s:=List([1..8],x->0); j:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-started8>285000000000 then Print("time cap ",n," ",i,"\n"); break; fi;
   P:=SmallGroup(n,i); j:=j+1; X:=DerivedSubgroup(P); W:=CommutatorSubgroup(X,P);
   if not IsSubgroup(Centre(P),W) then continue; fi;
   e:=Maximum(2,Exponent(X),2*Exponent(W)); k:=e/2;
   gens:=GeneratorsOfGroup(P);
   for x in gens do
     for y in gens do
       c:=Comm(y,x);
       Assert(0,(x*y)^e=x^e*y^e*c^k and (x*y)^(2*e)=x^(2*e)*y^(2*e));
       Assert(0,c^k in Centre(P) and Comm(x^2,y)^k=One(P));
       for a in [2,3,4,8] do
         Assert(0,(x*y)^a=x^a*y^a*c^Binomial(a,2)*Comm(c,x)^Binomial(a,3)
                   *Comm(c,y)^(Binomial(a,2)+2*Binomial(a,3)));
       od;
     od;
   od;
   if not RankPGroup(P) in [3,4] or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   ms:=EvKernelsToC4(P); tt:=EvTriples(P); S:=0;
   for tr in tt[2] do
     for M in ms do
       if ClosureGroup(M,tr[1])=P then Mark8(P,M,tr[1],tt[1]{tr[2]},e,s); S:=S+1; fi;
       if S>=3 then break; fi;
     od;
     if S>=3 then break; fi;
   od;
 od;
 Print("order ",n," IDs ",j," ",s,"\n");
end;;
ControlP8:=function()
 local A,x,y,z,g,C,t,aut,act,Q,P,M,N,G,s,i,u,v,w,j,b,K;
 for i in [2,3] do
   A:=AbelianGroup(IsPcGroup,[4,4]);
   g:=IndependentGeneratorsOfAbelianGroup(A); x:=g[1]; z:=g[2];
   C:=CyclicGroup(IsPcGroup,4); g:=MinimalGeneratingSet(C);
   if i=2 then b:=z; else b:=z^-1; fi;
   aut:=GroupHomomorphismByImages(A,A,[x,z],[x*z,b]);
   act:=GroupHomomorphismByImages(C,Group(aut),g,[aut]);
   Q:=SemidirectProduct(C,act,A); y:=Image(Embedding(Q,1),g[1]);
   x:=Image(Embedding(Q,2),x); z:=Image(Embedding(Q,2),z);
   K:=CyclicGroup(IsPcGroup,8); P:=DirectProduct(Q,K);
   j:=Embedding(P,1); x:=Image(j,x); y:=Image(j,y); z:=Image(j,z);
   t:=Image(Embedding(P,2),MinimalGeneratingSet(K)[1]);
   M:=ClosureGroup(Image(j,Q),t^4); N:=Group(x^2,y^2,z,t); G:=List([x,y,x*y],u->ClosureGroup(N,u));
   Assert(0,Size(P)=512 and NilpotencyClassOfGroup(P)=i and Exponent(DerivedSubgroup(P))=4);
   Assert(0,Index(P,M)=4 and Index(P,N)=4 and ClosureGroup(M,N)=P);
   s:=List([1..8],x->0); Mark8(P,M,N,G,4,s);
   Assert(0,s[6]=1); Print("control 512 class ",i," ",s,"\n");
   if i=2 then
     for A in [DihedralGroup(IsPcGroup,8),Q] do
       C:=CyclicGroup(IsPcGroup,4); K:=ElementaryAbelianGroup(IsPcGroup,4);
       P:=DirectProduct(A,C,K);
       M:=ClosureGroup(Image(Embedding(P,1)),Image(Embedding(P,3)));
       N:=ClosureGroup(Image(Embedding(P,1)),Image(Embedding(P,2)));
       g:=MinimalGeneratingSet(K);
       G:=List([g[1],g[2],g[1]*g[2]],v->ClosureGroup(N,Image(Embedding(P,3),v)));
       s:=List([1..8],x->0); Mark8(P,M,N,G,4,s);
       Assert(0,s[8]=1); Print("top control ",Size(P)," ",s,"\n");
     od;
   fi;
 od;
end;;
Print("markings eGe4 class3 threshold noOddN spansM evenRoots smallGamma\n");
ControlP8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..125],i->1+18*i);
 elif n=256 then ids:=List([0..112],i->1+491*i);
 else ids:=Union(List([0..120],i->1+85001*i),[3,8,9,91,104,106]); fi;
 BatchP8(n,ids);
od;
Print("powers complete\n");
QUIT;
