SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
start8:=NanosecondsSinceEpoch();;
R8:=Y->ClosureGroup(FrattiniSubgroup(DerivedSubgroup(Y)),CommutatorSubgroup(DerivedSubgroup(Y),Y));;
CheckC8:=function(P,M,N,G,s)
 local H,F,A,X,D,t,us,c,n,Bk,Ek,r,d,sz,i,k,v,a,W,J,Q,Y,b,z,zero,rs,ds,phi;
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); D:=Intersection(M,N);
 Assert(0,H=F and IsSubgroup(F,CommutatorSubgroup(D,P)));
 A:=List(G,DerivedSubgroup); X:=DerivedSubgroup(P);
 t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
 us:=List(G,g->First(GeneratorsOfGroup(Intersection(g,M)),x->not x in D));
 c:=List(us,u->Comm(u,t));
 s[1]:=s[1]+1;
 Assert(0,Product(c) in F and List(c,x->ClosureGroup(F,x))=A);
 if ForAll(A,a->a<>F) then
   s[2]:=s[2]+1; Assert(0,Index(X,F)=4);
 fi;
 phi:=FrattiniSubgroup(N);
 for i in [1..3] do
   if A[i]<>F and IsSubgroup(phi,A[i]) and not IsSubgroup(F,Omega(A[i],2,1)) then
     s[3]:=s[3]+1;
     Assert(0,R8(G[i])=R8(N) and IsSubgroup(R8(N),CommutatorSubgroup(phi,G[i])));
     if Size(F)>1 then s[4]:=s[4]+1; fi;
   fi;
 od;
 if ForAll(G,g->R8(g)=R8(N)) then
   Assert(0,IsSubgroup(R8(N),R8(M)));
   if IsTrivial(R8(N)) and ForAny(A,a->IsSubgroup(phi,a)) then
     s[5]:=s[5]+1; Assert(0,IsTrivial(R8(P)));
   fi;
 fi;
 if AbelianInvariants(M)<>AbelianInvariants(N) then return; fi;
 s[6]:=s[6]+1;
 n:=First([2,4,8,16,32,64,128,256,512],k->ForAny(Elements(N),z->not z in D and z^k in F));
 Bk:=ClosureGroup(F,List(GeneratorsOfGroup(N),x->x^n));
 Ek:=ClosureGroup(F,List(GeneratorsOfGroup(D),x->x^n));
 r:=List(us,u->u^n); Assert(0,Product(r) in Bk and Number(r,z->z in Bk)=1);
 Assert(0,ForAll(r,z->(z in Bk)=(z in Ek)));
 sz:=[];
 for i in [1..3] do
   k:=2*Index(N,ClosureGroup(Bk,[c[i],r[i]]));
   Assert(0,k=Product(List(AbelianInvariants(G[i]),m->Minimum(m,n))));
   Add(sz,k);
 od;
 if Length(Set(sz))=1 then
   s[7]:=s[7]+1;
   Assert(0,Number(c,z->z in Bk)=1);
   i:=PositionProperty(r,z->z in Bk);
   Assert(0,not c[i] in Bk);
   for k in [1..3] do
     if k<>i then Assert(0,r[k]*c[i] in Bk); fi;
   od;
 fi;
end;;
ControlC8:=function()
 local A,as,y,z,a,x,t,ax,C,B,act,M,g,at,P,N,j,s,G;
 A:=AbelianGroup(IsPcGroup,[4,4,2]); as:=SortedList(IndependentGeneratorsOfAbelianGroup(A),{u,v}->Order(u)>Order(v));
 a:=as[1]; y:=as[2]; z:=as[3];
 ax:=GroupHomomorphismByImages(A,A,as,[a,y*z,z]);
 C:=CyclicGroup(IsPcGroup,2); g:=MinimalGeneratingSet(C);
 act:=GroupHomomorphismByImages(C,Group(ax),g,[ax]);
 M:=SemidirectProduct(C,act,A); x:=Image(Embedding(M,1),g[1]); j:=Embedding(M,2);
 a:=Image(j,a); y:=Image(j,y); z:=Image(j,z);
 at:=GroupHomomorphismByImages(M,M,[a,x,y,z],[a*z,x*y^2,y*a^2,z]);
 B:=CyclicGroup(IsPcGroup,4); g:=MinimalGeneratingSet(B);
 act:=GroupHomomorphismByImages(B,Group(at),g,[at]);
 P:=SemidirectProduct(B,act,M); t:=Image(Embedding(P,1),g[1]); j:=Embedding(P,2);
 a:=Image(j,a); y:=Image(j,y); x:=Image(j,x); z:=Image(j,z);
 M:=Image(j,M); N:=Group(a,y^2,z,t); G:=List([x,y,x*y],u->ClosureGroup(N,u));
 Assert(0,Size(P)=256 and Size(N)=64 and Size(M)=64 and IsNormal(P,N) and IsNormal(P,M));
 s:=List([1..7],i->0); CheckC8(P,M,N,G,s);
 Assert(0,s[7]=1 and s[4]=1 and s[5]=1);
 Print("control ",s," kernel IDs ",List([M,N],IdGroup)," overgroup IDs ",List(G,IdGroup),"\n");
end;;
BatchC8:=function(n,ids)
 local s,k,i,P,ms,tt,tr,M,F,j;
 s:=List([1..7],i->0); k:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-start8>300000000000 then Print("time cap before ",n," ",i,"\n"); break; fi;
   k:=k+1; P:=SmallGroup(n,i);
   if not RankPGroup(P) in [3,4] or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   ms:=EvKernelsToC4(P); tt:=EvTriples(P); j:=0;
   for tr in tt[2] do
     F:=DerivedSubgroup(tr[1]);
     for M in ms do
       if DerivedSubgroup(M)=F and ClosureGroup(M,tr[1])=P then
         CheckC8(P,M,tr[1],tt[1]{tr[2]},s); j:=j+1;
       fi;
       if j=4 then break; fi;
     od;
     if j=4 then break; fi;
   od;
 od;
 Print("order ",n," IDs ",k," ",s,"\n");
end;;
Print("common faithful deepInvolution deepNontrivial central equalAb firstThresholdTie\n");
ControlC8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..155],i->1+15*i);
 elif n=256 then ids:=List([0..151],i->1+369*i);
 else ids:=Union(List([0..160],i->1+65003*i),[3,8,9,91,104,106]); fi;
 BatchC8(n,ids);
od;
Print("common complete\n");
QUIT;
