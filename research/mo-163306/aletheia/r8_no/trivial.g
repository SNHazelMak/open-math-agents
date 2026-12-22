SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Started8:=NanosecondsSinceEpoch();;
R8:=Y->ClosureGroup(FrattiniSubgroup(DerivedSubgroup(Y)),CommutatorSubgroup(DerivedSubgroup(Y),Y));;
Triv8:=function(P,M,N,G,s)
 local F,H,X,J,U,A,R,B,T,D,ph,S,x,y,c,Z,k,a,b,active,i,f,h,ds,E,e,Y,K,r,n,ev,ext,aa,bb,v,xx,os,I;
 F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P);
 D:=Intersection(M,N); J:=Intersection(F,H); R:=R8(N); ph:=FrattiniSubgroup(N);
 s[1]:=s[1]+1;
 Assert(0,IsSubgroup(F,CommutatorSubgroup(N,P)) and ForAll(G,g->DerivedSubgroup(g)=F));
 Assert(0,IsSubgroup(R,CommutatorSubgroup(F,P)) and IsSubgroup(R,CommutatorSubgroup(ph,P))
    and IsSubgroup(R,CommutatorSubgroup(X,N)) and ForAll(G,g->R8(g)=R));
 U:=List(G,g->First(GeneratorsOfGroup(Intersection(M,g)),u->not u in D));
 x:=U[1]; y:=U[2]; c:=Comm(x,y); S:=List(U,u->u^2);
 Assert(0,X=ClosureGroup(F,c) and c^2 in F and Product(S)*c^-1 in ph);
 Assert(0,ForAll([1..3],i->(S[i] in ph)=(RankPGroup(G[i])=RankPGroup(N)+1)));
 if IdGroup(M)=IdGroup(N) then
   s[2]:=s[2]+1;
   if Length(Set(G,RankPGroup))=1 then Assert(0,ForAll(S,z->not z in ph)); fi;
 fi;
 if X=F then return; fi;
 s[3]:=s[3]+1;
 Assert(0,Index(H,J)=2 and J=CommutatorSubgroup(D,M));
 if Size(H)=Size(F) then
   s[4]:=s[4]+1;
   Assert(0,Index(F,J)=2 and R8(P)=ClosureGroup(R8(M),R) and IsSubgroup(J,R8(P)));
   if IdGroup(M)=IdGroup(N) and IsSubgroup(J,Omega(H,2,1)) then
     s[5]:=s[5]+1; Assert(0,Omega(H,2,1)=Omega(F,2,1));
   fi;
 fi;
 if not IsSubgroup(J,Omega(H,2,1)) then Assert(0,c^2 in R); fi;
 if not c^2 in R then return; fi;
 s[6]:=s[6]+1;
 for x in U do for y in U do
   Assert(0,Comm(x^2,y)*Comm(Comm(x,y),x)^-1 in R);
 od; od;
 active:=Filtered(U,x->not Comm(c,x) in R);
 Assert(0,(Length(active)>0)=(R8(P)<>R));
 if Length(active)>0 then
   s[7]:=s[7]+1;
   Assert(0,not c in ph and Length(active) in [2,3]);
   if ForAll(S,z->not z in ph) then
     s[8]:=s[8]+1;
     Assert(0,Index(ClosureGroup(ph,[c,S[1],S[2]]),ph)=8);
     Assert(0,Index(FrattiniSubgroup(P),ph)=8);
     T:=ClosureGroup(FrattiniSubgroup(D),J);
     Assert(0,Index(ClosureGroup(T,[c,S[1],S[2]]),T)=8);
     Assert(0,RankPGroup(M)=LogInt(Index(D,T),2)-1);
     if Size(H)=Size(F) and RankPGroup(M)=RankPGroup(N) then
       s[9]:=s[9]+1;
       Assert(0,Intersection(T,F)=J and Intersection(T,H)=J);
     fi;
   fi;
 fi;
 if Size(F)<>Size(H) then return; fi;
 T:=ClosureGroup(FrattiniSubgroup(D),J);
 if Intersection(T,H)<>J or Intersection(T,F)<>J then return; fi;
 s[10]:=s[10]+1;
 Assert(0,AbelianInvariants(D/H)=AbelianInvariants(D/F));
 B:=Filtered(Elements(N),z->not z in D);
 n:=First([2,4,8,16,32,64,128,256,512],k->ForAny(B,z->z^k in F));
 if n<4 then return; fi;
 s[11]:=s[11]+1;
 ext:=[]; ev:=[];
 for i in [1..3] do
    K:=Intersection(G[i],M);
    aa:=Number(Elements(K),z->not z in D and z^n in H);
    bb:=Number(Elements(G[i]),z->not z in N and z^n in F);
    Assert(0,ForAll(Elements(K),z->(z^n in H)=(z^n in F)));
    Assert(0,bb=2*aa);
    Add(ext,aa); Add(ev,bb);
 od;
 if AbelianInvariants(M)=AbelianInvariants(N) then
   s[12]:=s[12]+1; Assert(0,Number(ext,z->z>0)=1 and Length(Set(G,AbelianInvariants))>1);
 fi;
end;;
BatchT8:=function(n,ids)
 local s,i,P,ts,ms,tr,g,M,k,done,vis;
 s:=List([1..12],x->0); vis:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-Started8>330000000000 then Print("time cap before ",n," ",i,"\n"); break; fi;
   vis:=vis+1; P:=SmallGroup(n,i);
   if RankPGroup(P)<3 or RankPGroup(P)>4 or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   ts:=EvTriples(P); ms:=EvKernelsToC4(P); done:=0;
   for tr in ts[2] do
     if not IsSubgroup(DerivedSubgroup(tr[1]),CommutatorSubgroup(tr[1],P)) then continue; fi;
     for M in ms do
       if ClosureGroup(M,tr[1])=P then Triv8(P,M,tr[1],ts[1]{tr[2]},s); done:=done+1; fi;
       if done=6 then break; fi;
     od;
     if done=6 then break; fi;
   od;
 od;
 Print("order ",n," ids ",vis," ",s,"\n");
end;;
Control8:=function()
 local A,Y,g,x,t,c,z,d,y,B,ax,at,aut,act,P,i,j,M,N,G,s;
 A:=AbelianGroup(IsPcGroup,[4,2,2,2]); g:=SortedList(IndependentGeneratorsOfAbelianGroup(A),{a,b}->Order(a)>Order(b));
 Assert(0,List(g,Order)=[4,2,2,2]);
 y:=g[1]; c:=g[2]; z:=g[3]; d:=g[4];
 ax:=GroupHomomorphismByImages(A,A,g,[y*c,c*z,z,d]);
 at:=GroupHomomorphismByImages(A,A,g,[y,c,z,d*z]);
 aut:=Group(ax,at); B:=AbelianGroup(IsPcGroup,[4,4]); g:=IndependentGeneratorsOfAbelianGroup(B);
 act:=GroupHomomorphismByImages(B,aut,g,[ax,at]);
 P:=SemidirectProduct(B,act,A); i:=Embedding(P,1); j:=Embedding(P,2);
 x:=Image(i,g[1]); t:=Image(i,g[2]); y:=Image(j,y); c:=Image(j,c); z:=Image(j,z); d:=Image(j,d);
 M:=Group(x,y,c,z,d); N:=Group(t,x^2,y^2,c,z,d);
 G:=List([x,y,x*y],u->ClosureGroup(N,u));
 Assert(0,Size(P)=512 and Size(M)=128 and Size(N)=128 and ClosureGroup(M,N)=P);
 s:=List([1..12],u->0); Triv8(P,M,N,G,s);
 Assert(0,s[8]=1); Print("active control (unequal kernels) ",s,"\n");
end;;
Print("trivial isoMN strict equalDerived omegaDescent cSquare active independent equalRank primitive nGe4 equalAb\n");
Control8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=Union(List([0..335],i->1+6*i),[696,1614,1615]);
 elif n=256 then ids:=Union(List([0..200],i->1+277*i),[10313]);
 else ids:=Union(List([0..240],i->1+43081*i),[3,8,9,91,104,106]); fi;
 BatchT8(n,ids);
od;
Print("trivial complete\n");
QUIT;
