# Local tensor and split-group tests; no periodic examples are assumed.
SizeScreen([220,40]);;
T2Log:=n->LogInt(n,2);;
T2Rank:=G->Length(AbelianInvariants(G));;
T2Q:=function(G,k)
  local i;
  for i in [1..k] do G:=G/Centre(G); od;
  return T2Log(Size(G));
end;;
T2Acts:=function(B,M)
  return ForAny(GeneratorsOfGroup(B),b->ForAny(GeneratorsOfGroup(M),z->Image(b,z)<>z));
end;;
T2Needs:=function(prop,msg)
  if not prop then Error(msg); fi;
end;;
T2Count:=rec(tensor:=0,eligible:=0,strictcase:=0,tiecase:=0,sharp:=0,
             extra:=0,m6:=0,split:=0,splitact:=0,smallrank:=0,special:=0,
             direct:=0,nodirect:=0,splitout:=0,quot:=0,lowclass:=0);;

T2Shifts:=function(P,S)
  local gs,x,z,L,gen;
  gs:=MinimalGeneratingSet(P); L:=[];
  for x in gs do
    for z in GeneratorsOfGroup(S) do
      gen:=List(gs,y->y);
      gen[Position(gs,x)]:=x*z;
      Add(L,GroupHomomorphismByImages(P,P,gs,gen));
    od;
  od;
  return Group(L);
end;;
T2Tensor:=function(P,B,VH,E,K)
  local s,d,m,H,pc,F,I,J,w,h,e2,ell,v,rhs,R,j,j2,special,eligible;
  s:=T2Rank(VH); d:=T2Rank(P); m:=d*s;
  T2Needs(IsSubgroup(B,E) and IsSubgroup(B,K),"missing kernel");
  pc:=IsomorphismPcGroup(B); H:=Image(pc); F:=Image(pc,E); I:=Image(pc,K);
  T2Needs(IsElementaryAbelian(F) and Size(F)=2^m and IsNormal(H,F),"tensor dimension");
  T2Needs(IsSubgroup(Centralizer(H,F),I),"inner action");
  w:=T2Log(Size(Intersection(F,Centre(H))));
  h:=T2Log(Index(H,Centralizer(H,F)));
  J:=NaturalHomomorphismByNormalSubgroup(H,Centre(H));
  R:=PreImage(J,Centre(Image(J)));
  e2:=T2Log(Size(Intersection(F,R)));
  T2Needs(m<=w*2^h and e2<=w*(1+Minimum(h,T2Rank(H))),"module estimates");
  T2Count.tensor:=T2Count.tensor+1;
  special:=w=s and s<d and T2Acts(B,VH);
  eligible:=w<Minimum(d,s) or special;
  if not eligible then return [m,w,h,-1]; fi;
  T2Count.eligible:=T2Count.eligible+1;
  if special then T2Count.tiecase:=T2Count.tiecase+1;
  else T2Count.strictcase:=T2Count.strictcase+1; fi;
  if m>=6 then T2Count.m6:=T2Count.m6+1; fi;
  ell:=T2Q(P,3); v:=T2Log(Index(H,R));
  T2Needs(IsSubgroup(Centralizer(H,F),R),"Z2 acts nontrivially");
  rhs:=h+Maximum(0,m-w*(1+Minimum(h,T2Rank(H))))+ell;
  j:=ClosureGroup(I,F); j2:=Intersection(j,R);
  T2Needs(Index(j,ClosureGroup(F,j2))>=2^ell,"inner quotient");
  T2Needs(v>=h+m-e2+ell and v>=rhs,"second central bound");
  if ell>0 then T2Count.extra:=T2Count.extra+1; fi;
  if v=rhs then
    if T2Count.sharp<5 then
      Print("sharp tensor [id,|B|,m,w,h,ell,v] = ",[IdGroup(P),Size(B),m,w,h,ell,v],"\n");
    fi;
    T2Count.sharp:=T2Count.sharp+1;
  fi;
  return [m,w,h,rhs];
end;;

# A product of torsion layers with postcomposition, in pc form.
T2Split:=function(P,B,tw)
  local iso,H,L,M,keys,i,gens,act,acts,mu,X,pc;
  iso:=IsomorphismPermGroup(B); H:=Image(iso);
  L:=List(tw,a->Omega(Centre(P),2,a)); M:=DirectProduct(L); keys:=[];
  for i in [1..Length(L)] do
    Append(keys,List(GeneratorsOfGroup(L[i]),x->[i,x]));
  od;
  gens:=List(keys,k->Image(Embedding(M,k[1]),k[2]));
  act:=a->GroupHomomorphismByImages(M,M,gens,
                List(keys,k->Image(Embedding(M,k[1]),Image(a,k[2]))));
  acts:=List(GeneratorsOfGroup(H),h->act(PreImagesRepresentative(iso,h)));
  mu:=GroupHomomorphismByImages(H,Group(acts),GeneratorsOfGroup(H),acts);
  X:=SemidirectProduct(H,mu,M); pc:=IsomorphismPcGroup(X);
  return [Image(pc),Image(pc,Image(Embedding(X,1))),Image(pc,Image(Embedding(X,2)))];
end;;
T2Delta:=function(G)
  local Z,j,D,delta;
  Z:=Centre(G); delta:=0;
  for j in Set(AbelianInvariants(Z)) do
    D:=ClosureGroup(DerivedSubgroup(G),Agemo(G,2,T2Log(j)));
    if ForAny(Elements(Z),z->Order(z)=j and not z^(j/2) in D) then delta:=delta+1; fi;
  od;
  return delta;
end;;
T2Outer:=function(G,A,tw)
  local delta,inn,T,base,r,d,hom,pc,H,I;
  if IsAbelian(G) or Size(A)<>2^T2Log(Size(A)) then return; fi;
  delta:=T2Delta(G); r:=T2Rank(Centre(G)); d:=T2Rank(G);
  pc:=IsomorphismPcGroup(A); H:=Image(pc);
  inn:=Image(pc,InnerAutomorphismsAutomorphismGroup(A));
  T:=Centralizer(H,inn); base:=Index(T,Intersection(T,inn));
  hom:=Product(AbelianInvariants(G),a->Product(AbelianInvariants(Centre(G)),b->Minimum(a,b)));
  T2Needs(Size(T)*2^delta>=hom and T2Log(Index(inn,Intersection(T,inn)))=T2Q(G,2),"central count");
  if delta>0 then
    T2Needs(base>=2^(d+r-2),"direct-factor shears");
    T2Count.direct:=T2Count.direct+1;
  else
    T2Count.nodirect:=T2Count.nodirect+1;
  fi;
  if tw<>[] then
    T2Count.splitout:=T2Count.splitout+1;
    if tw=[1] then T2Needs(base>=2^r,"all socle shifts"); fi;
  fi;
end;;
T2CheckQuot:=function(P)
  local n,v,b,l,ub;
  if IsCyclic(P) then return; fi;
  v:=T2Q(P,2); n:=T2Log(Size(Centre(P)));
  b:=Reversed(SortedList(List(AbelianInvariants(P),T2Log)));
  l:=T2Log(Size(P))-n;
  ub:=b[2]+Sum(b{[2..Length(b)]});
  if v=0 then T2Needs(l<=ub,"class-two bound");
  else T2Needs(l<=1+v*(v-1)/2+ub,"quotient bound"); fi;
  T2Count.quot:=T2Count.quot+1;
  if NilpotencyClassOfGroup(P)<=3 then
    T2Needs(l<=ub+b[2]+Sum([2..Length(b)],i->(i-1)*b[i]),"class-three bound");
    T2Count.lowclass:=T2Count.lowclass+1;
  fi;
end;;
T2Test:=function(P,doSplit)
  local A,B,S,E,K,R,tw,a,data,X,H,M,U,W,Z,r,d,ep,pass,XLIMIT;
  if IsCyclic(P) then return; fi;
  S:=Intersection(Omega(Centre(P),2,1),FrattiniSubgroup(P));
  if Size(S)=1 then return; fi;
  A:=AutomorphismGroup(P);
  if Size(A)=2^T2Log(Size(A)) then B:=A; else B:=SylowSubgroup(A,2); fi;
  E:=T2Shifts(P,S); K:=InnerAutomorphismsAutomorphismGroup(A);
  R:=T2Tensor(P,B,S,E,K);
  if B<>A then return; fi;
  T2Outer(P,A,[]);
  if not doSplit or IsCyclic(Centre(P)) then return; fi;
  for tw in [[1],[2],[1,2]] do
    a:=Maximum(tw);
    XLIMIT:=Size(A)*Product(tw,k->Size(Omega(Centre(P),2,k)));
    if XLIMIT>2^14 or 2^a>Exponent(Centre(P)) then continue; fi;
    data:=T2Split(P,B,tw); X:=data[1]; H:=data[2]; M:=data[3];
    Z:=Centre(X); U:=Intersection(Z,M); W:=Intersection(Z,H);
    r:=T2Rank(Z); d:=T2Rank(X);
    T2Needs(Size(Z)=Size(U)*Size(W) and Size(X)=XLIMIT and T2Rank(U)>=Length(tw),"split centre");
    T2Needs(d=T2Rank(H)+T2Rank(M/CommutatorSubgroup(M,H)),"split rank");
    T2Count.split:=T2Count.split+1;
    T2CheckQuot(X);
    if R[4]>=0 then T2Needs(T2Q(X,2)>=R[4],"split tensor bound"); fi;
    if Maximum(AbelianInvariants(P))>2^a then
      T2Count.splitact:=T2Count.splitact+1;
      T2Needs(not T2Acts(Intersection(E,Centre(B)),Omega(Centre(P),2,a)) and R[2]<=T2Rank(W),"fixed shifts");
      if R[1]>=6 and T2Rank(S)>=2 and T2Rank(P)>=3 and r<=3 then
        T2Count.smallrank:=T2Count.smallrank+1;
        T2Needs(R[4]>=0 and T2Q(X,2)>=R[3]+Maximum(0,R[1]-(r-1)*d)+T2Q(P,3),"small rank");
        if r=2 then T2Needs(T2Q(X,2)>=5,"rank-two bound"); fi;
      fi;
    fi;
    if d=3 and not IsAbelian(H) then
      T2Count.special:=T2Count.special+1;
      T2Needs(IsSubgroup(FrattiniSubgroup(X),Z),"Frattini at d=3");
    fi;
    if Size(X)<=1024 and Size(W)>1 then T2Outer(X,AutomorphismGroup(X),tw); fi;
  od;
end;;

for n in [4,8,16,32,64,128] do
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i); T2CheckQuot(P);
    if n<128 or (i mod 11=1 and T2Rank(Centre(P))>=2) then T2Test(P,n<=64); fi;
  od;
  Print("through ",n,": ",T2Count.tensor," tensor groups, ",T2Count.eligible," satisfy bound hypotheses\n");
od;
Print(T2Count,"\nT2 GROUP CHECK PASS\n");
QUIT;
