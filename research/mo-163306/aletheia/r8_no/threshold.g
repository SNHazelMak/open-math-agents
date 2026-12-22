SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
start8:=NanosecondsSinceEpoch();;
Invol8:=Y->Subgroup(Y,Filtered(Elements(Y),a->a^2=One(Y)));;
Threshold8:=function(P,M,N,G,s)
 local F,H,X,D,A,t,k,n,i,Z,W,E,cut,ok,v,K,r,T,b,e,g,ph,sh,small,cnt,z,I;
 F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P);
 A:=List(G,DerivedSubgroup); D:=Intersection(M,N);
 t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
 s[1]:=s[1]+1;
 if IsSubgroup(Centre(P),X) and IsElementaryAbelian(X) then
   s[2]:=s[2]+1;
   for k in [4,8,16,32,64,128,256,512] do
     W:=Filtered(Elements(P),x->x^k=One(P)); Z:=Subgroup(P,W);
     Assert(0,Size(Z)=Length(W));
     if not IsSubgroup(M,Z) then
       if Index(Z,Intersection(M,Z))=4 then
         Assert(0,k=4); s[3]:=s[3]+1;
         z:=First(W,x->not x^2 in M)^2;
         Assert(0,z in Centre(P) and z in N and not z in M and Order(z)=2);
         I:=Y->Number(Elements(Y),a->a^2=One(P));
         Assert(0,I(N)=2*I(D) and ForAll(G,g->I(g)=2*I(Intersection(M,g))));
         Assert(0,DerivedSubgroup(Invol8(P))=DerivedSubgroup(Invol8(M))
              and DerivedSubgroup(Invol8(N))=DerivedSubgroup(Invol8(D)));
       fi;
       break;
     fi;
   od;
 fi;
 for n in [2,4,8,16,32,64,128,256,512] do
   for i in [1..3] do
     v:=First(GeneratorsOfGroup(Intersection(M,G[i])),x->not x in D);
     Z:=ClosureGroup(A[i],Concatenation(List(GeneratorsOfGroup(N),x->x^n),[v^n]));
     Assert(0,2*Index(N,Z)=Product(List(AbelianInvariants(G[i]),m->Minimum(m,n))));
   od;
   if ForAny(Elements(N),x->not x in D and x^n in F) then break; fi;
 od;
 if n<4 then return; fi;
 s[4]:=s[4]+1;
 cut:=Number(Elements(D),x->x^n in H);
 if Size(F)<>Size(H) or Number(Elements(D),x->x^n in F)<>cut or
       Number(Elements(N),x->x^n in F)<>Number(Elements(M),x->x^n in H) then return; fi;
 s[5]:=s[5]+1;
 ph:=Subgroup(D,List(Elements(D),x->x^(n/2)));
 if not ForAll(A,a->Intersection(ph,a)=Intersection(ph,H)) then return; fi;
 s[6]:=s[6]+1; sh:=[]; cnt:=[];
 for i in [1..3] do
   Z:=Filtered(Elements(G[i]),x->x^n in A[i]);
   b:=Number(Z,x->x in M);
   Assert(0,b in [cut,2*cut] and Length(Z)/b in [2,4]);
   Add(sh,b); Add(cnt,Length(Z));
   g:=First(Z,x->not x^2 in M);
   if g<>fail then
     s[7]:=s[7]+1; Assert(0,Length(Z)=4*b and not g^n in F and g^4 in D);
     if n=4 then Assert(0,t^4 in ClosureGroup(A[i],FrattiniSubgroup(D))); fi;
   else Assert(0,Length(Z)=2*b); fi;
 od;
 Assert(0,Number(sh,b->b=2*cut)=1);
 if Length(Set(cnt))=1 then
   s[8]:=s[8]+1; Assert(0,cnt[1]=4*cut);
 fi;
end;;
ControlT8:=function()
 local r,P,M,N,G,g,t,x,y,s,z,at,C,act,Y,j,q;
 for r in [2,3] do
   P:=AbelianGroup(IsPcGroup,[2^(r+1),2^(r+1),2]); g:=SortedList(IndependentGeneratorsOfAbelianGroup(P),{a,b}->Order(a)>Order(b));
   t:=g[1]; y:=g[2]; x:=g[3]*t^2;
   M:=Group(x,y); N:=Group(t,y^2); G:=List([x,y,x*y],u->ClosureGroup(N,u));
   Assert(0,Index(P,M)=4 and Index(P,N)=4 and ClosureGroup(M,N)=P);
   s:=List([1..8],i->0); Threshold8(P,M,N,G,s);
   Assert(0,s[6]=1); Print("abelian control ",Size(P)," ",s,"\n");
 od;
 M:=AbelianGroup(IsPcGroup,[8,4,2]); g:=SortedList(IndependentGeneratorsOfAbelianGroup(M),{a,b}->Order(a)>Order(b));
 y:=g[1]; x:=g[2]; z:=g[3];
 at:=GroupHomomorphismByImages(M,M,g,[y*x^2,x*z,z]);
 C:=CyclicGroup(IsPcGroup,8); g:=MinimalGeneratingSet(C);
 act:=GroupHomomorphismByImages(C,Group(at),g,[at]); Y:=SemidirectProduct(C,act,M);
 t:=Image(Embedding(Y,1),g[1]); j:=Embedding(Y,2);
 y:=Image(j,y); x:=Image(j,x); z:=Image(j,z);
 q:=NaturalHomomorphismByNormalSubgroup(Y,Group(t^4*x^2)); P:=Image(q);
 y:=Image(q,y); x:=Image(q,x); z:=Image(q,z); t:=Image(q,t);
 M:=Group(y,x,z); N:=Group(t,y^2,z); G:=List([x,y,x*y],u->ClosureGroup(N,u));
 Assert(0,Size(P)=256 and Index(P,M)=4 and Index(P,N)=4 and ClosureGroup(M,N)=P and IsAbelian(N));
 s:=List([1..8],i->0); Threshold8(P,M,N,G,s);
 Assert(0,s[6]=1 and s[7]=1); Print("faithful control ",Size(P)," ",s,"\n");
end;;
BatchT8:=function(n,ids)
 local s,i,k,j,P,ms,tt,tr,M;
 s:=List([1..8],i->0); k:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-start8>300000000000 then Print("time cap before ",n," ",i,"\n"); break; fi;
   P:=SmallGroup(n,i); k:=k+1;
   if not RankPGroup(P) in [3,4] or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   ms:=EvKernelsToC4(P); tt:=EvTriples(P); j:=0;
   for tr in tt[2] do
     for M in ms do
       if ClosureGroup(M,tr[1])=P then Threshold8(P,M,tr[1],tt[1]{tr[2]},s); j:=j+1; fi;
       if j=3 then break; fi;
     od;
     if j=3 then break; fi;
   od;
 od;
 Print("order ",n," IDs ",k," ",s,"\n");
end;;
Print("total centralElementary centralAxis nGe4 matchingCounts commonCut oddLines compensation\n");
ControlT8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..110],i->1+21*i);
 elif n=256 then ids:=List([0..110],i->1+499*i);
 else ids:=Union(List([0..110],i->1+90001*i),[3,8,9,91,104,106]); fi;
 BatchT8(n,ids);
od;
Print("threshold complete\n");
QUIT;
