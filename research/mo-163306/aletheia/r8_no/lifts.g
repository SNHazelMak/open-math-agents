SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
started8:=NanosecondsSinceEpoch();;
CheckLifts8:=function(P,M,N,G,s)
 local D,X,H,F,U,J,K,R,A,t,ls,us,act,gs,a,w,z,L,B,ee,y,ov,c,i,h,v,cs,Y,q,cut;
 X:=DerivedSubgroup(P); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
 D:=Intersection(M,N); J:=Intersection(H,F); U:=ClosureGroup(H,F);
 s[1]:=s[1]+1;
 if ForAll(Elements(P),g->g in N or g^2<>One(P)) and
      Number(Elements(M),g->g^2=One(P))=Number(Elements(N),g->g^2=One(P)) then
   s[2]:=s[2]+1; Assert(0,Omega(P,2,1)=Omega(D,2,1));
 fi;
 if Index(H,J)<4 or RankPGroup(H/J)>2 then return; fi;
 if Index(H,J)>4 then s[9]:=s[9]+1; fi;
 R:=ClosureGroup(F,CommutatorSubgroup(D,M));
 A:=List(G,DerivedSubgroup);
 t:=First(GeneratorsOfGroup(N),x->not x^2 in M);
 ls:=List(G,Y->First(GeneratorsOfGroup(Intersection(Y,M)),u->not u in D));
 act:=List(ls,u->ClosureGroup(F,List(GeneratorsOfGroup(D),d->Comm(d,u))));
 gs:=List(G,Y->First(Elements(Y),g->not g in N and g^2=One(P)));
 us:=[];
 for i in [1..3] do
   if gs[i]=fail then Add(us,ls[i]);
   elif gs[i] in M then Add(us,gs[i]);
   else Add(us,gs[i]*t^2); fi;
 od;
 cs:=List(us,u->Comm(u,t));
 Assert(0,ForAll([1..3],i->IsSubgroup(act[i],Group(cs[i]^2))));
 Assert(0,IsSubgroup(U,R) and Index(U,R)<=2);
 if IsCyclic(H/J) then
   cut:=ClosureGroup(F,List(GeneratorsOfGroup(H),h->h^4));
   if R=U then
     s[3]:=s[3]+1; Assert(0,Length(Set(A,Size))>1);
   else
     s[4]:=s[4]+1;
     Assert(0,IsSubgroup(cut,CommutatorSubgroup(R,P)));
     Assert(0,ForAny(gs,g->g=fail));
   fi;
 else
   cut:=ClosureGroup(F,FrattiniSubgroup(H));
   s[5]:=s[5]+1;
   if not IsSubgroup(cut,CommutatorSubgroup(H,M)) then
     s[6]:=s[6]+1; Assert(0,ClosureGroup(R,cut)<>U and ForAny(gs,g->g=fail));
   fi;
 fi;
 if IsSubgroup(cut,CommutatorSubgroup(R,P)) then
   for i in [1..3] do
     if gs[i]<>fail then
       Assert(0,ForAll(GeneratorsOfGroup(P),w->Comm(us[i]^2,w) in cut));
     fi;
   od;
 fi;
 if fail in gs or IsCyclic(H/J) then return; fi;
 s[7]:=s[7]+1;
 Assert(0,IsSubgroup(cut,CommutatorSubgroup(H,M)) and Product(List(cs,c->c^2)) in cut);
 if Index(H,J)>4 then return; fi;
 if RankPGroup(H)<>2 or RankPGroup(F)<>2 or Size(H)<>Size(F)
    or FrattiniSubgroup(F)=J or not IsSubgroup(FrattiniSubgroup(F),CommutatorSubgroup(F,N)) then return; fi;
 s[8]:=s[8]+1;
 K:=FrattiniSubgroup(F); L:=Intersection(J,K); B:=ClosureGroup(J,K);
 Assert(0,IsSubgroup(L,CommutatorSubgroup(H,X)));
 for i in [1..3] do
   c:=cs[i]; Assert(0,Comm(us[i]^2,t) in B and c^2 in ClosureGroup(H,K));
   Assert(0,IsSubgroup(ClosureGroup(B,c^2),FrattiniSubgroup(A[i])));
 od;
end;;
ControlsL8:=function()
 local A,B,g,x,y,z,C,j,Q,h,P,t,u,M,N,G,s,k,f,act,w,base;
 for k in [1..8] do
   if k in [1,2] then
     A:=AbelianGroup(IsPcGroup,[4,4]); g:=IndependentGeneratorsOfAbelianGroup(A);
     x:=g[1]; z:=g[2]; C:=CyclicGroup(IsPcGroup,4);
     f:=GroupHomomorphismByImages(A,A,g,[x*z,z^((-1)^k)]);
   elif k=3 then
     A:=ElementaryAbelianGroup(IsPcGroup,8); g:=IndependentGeneratorsOfAbelianGroup(A);
     x:=g[1]; z:=g[2]; w:=g[3]; C:=CyclicGroup(IsPcGroup,4);
     f:=GroupHomomorphismByImages(A,A,g,[x*z,z*w,w]);
   elif k in [4,6] then
     A:=DihedralGroup(IsPcGroup,2^(k/2+2)); B:=CyclicGroup(IsPcGroup,2); Q:=DirectProduct(A,B);
     x:=Image(Embedding(Q,1),First(Elements(A),a->Order(a)=2 and not a in Centre(A)));
     y:=Image(Embedding(Q,2),MinimalGeneratingSet(B)[1]);
     base:=Group(Image(Embedding(Q,1),First(Elements(A),a->Order(a)=Size(A)/2)));
   elif k=7 then
     Q:=DihedralGroup(IsPcGroup,32); base:=DerivedSubgroup(Q);
     x:=First(Elements(Q),a->Order(a)=16); y:=First(Elements(Q),a->Order(a)=2 and not a in Centre(Q));
   else
     A:=DihedralGroup(IsPcGroup,8); B:=DihedralGroup(IsPcGroup,8);
     if k=8 then B:=DihedralGroup(IsPcGroup,16); fi;
     Q:=DirectProduct(A,B);
     base:=Group(Image(Embedding(Q,1),First(Elements(A),a->Order(a)=4)),
                 Image(Embedding(Q,2),First(Elements(B),a->Order(a)=Size(B)/2)));
     x:=Image(Embedding(Q,1),First(Elements(A),a->Order(a)=2 and not a in Centre(A)));
     y:=Image(Embedding(Q,2),First(Elements(B),a->Order(a)=2 and not a in Centre(B)));
   fi;
   if k<=3 then
     g:=MinimalGeneratingSet(C);
     act:=GroupHomomorphismByImages(C,Group(f),g,[f]); Q:=SemidirectProduct(C,act,A);
     y:=Image(Embedding(Q,1),g[1]); x:=Image(Embedding(Q,2),x);
     base:=ClosureGroup(DerivedSubgroup(Q),[x^2,y^2]);
   fi;
   P:=DirectProduct(Q,CyclicGroup(IsPcGroup,4)); j:=Embedding(P,1);
   M:=Image(j,Q); N:=ClosureGroup(Image(j,base),Image(Embedding(P,2)));
   G:=List([x,y,x*y],u->ClosureGroup(N,Image(j,u)));
   Assert(0,Index(P,M)=4 and Index(P,N)=4 and ClosureGroup(M,N)=P and Length(Set(G))=3);
   s:=List([1..9],x->0); CheckLifts8(P,M,N,G,s);
   Assert(0,s[[4,4,6,3,7,3,4,7][k]]=1); Print("control ",k," order ",Size(P)," ",s,"\n");
 od;
end;;
BatchL8:=function(n,ids)
 local i,P,s,j,ms,tt,tr,M,k;
 s:=List([1..9],x->0); j:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-started8>285000000000 then Print("time cap ",n," ",i,"\n"); break; fi;
   P:=SmallGroup(n,i); j:=j+1;
   if not RankPGroup(P) in [3,4] or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   ms:=EvKernelsToC4(P); tt:=EvTriples(P); k:=0;
   for tr in tt[2] do
     for M in ms do
       if ClosureGroup(M,tr[1])=P then CheckLifts8(P,M,tr[1],tt[1]{tr[2]},s); k:=k+1; fi;
       if k>=4 then break; fi;
     od;
     if k>=4 then break; fi;
   od;
 od;
 Print("order ",n," IDs ",j," ",s,"\n");
end;;
Print("markings commonInvolutions cyclicFull cyclicHalf planeModTwo transvection allLifts rankPair largerT\n");
ControlsL8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..125],i->1+18*i);
 elif n=256 then ids:=List([0..112],i->1+491*i);
 else ids:=Union(List([0..120],i->1+85001*i),[3,8,9,91,104,106]); fi;
 BatchL8(n,ids);
od;
Print("lifts complete\n");
QUIT;
