SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;

H5Ab:=function(X)
 local A;
 A:=Filtered(AllSubgroups(X),a->IsAbelian(a) and Exponent(a)<=4);
 return [Filtered(A,a->Exponent(a)<=2),A];
end;;
H5Max:=function(L)
 local m;
 m:=Maximum(List(L,Size));
 return Filtered(L,a->Size(a)=m);
end;;
H5Check:=function(P,M,N,G,D,U,W,R,cache,st)
 local r,d,Y,ls,e,mx,a,b,A,L,F,i,v,s,Q;
 r:=Index(W,R); Y:=List(G,Soc2); d:=List(Y,y->Index(W,y));
 Assert(0,R=Intersection(U,W) and Y=List(G,g->Centralizer(W,g)));
 Assert(0,ForAll(Combinations([1..3],2),c->Intersection(Y[c[1]],Y[c[2]])=R and d[c[1]]*d[c[2]]>=r));
 if Size(U)=Size(W) and Length(Set(d))=1 then st[3]:=st[3]+1;fi;
 ls:=[];
 for Q in Concatenation([M,N,D],G) do
  i:=Position(cache[1],Q);
  if i=fail then Add(cache[1],Q);Add(cache[2],H5Ab(Q));i:=Length(cache[1]);fi;
  Add(ls,cache[2][i]);
 od;
 for e in [1,2] do
  L:=List(ls,x->x[e]);mx:=List(L,H5Max);a:=List(mx,x->Size(x[1]));
  for v in [1..3] do
   for A in L[v+3] do
    if IsSubset(N,A) then continue;fi;
    st[4]:=st[4]+1;
    Assert(0,Size(A)*d[v]<=2*a[2]);
   od;
   if d[v]>=4 then
    st[5]:=st[5]+1;
    Assert(0,Length(mx[v+3])=Length(mx[2]) and ForAll(mx[v+3],x->x in mx[2]));
   fi;
  od;
  for A in L[1] do
   b:=Intersection(A,D);if Index(A,b)<>4 then continue;fi;
   st[6]:=st[6]+1;
   Assert(0,Size(A)*r<=4*a[3]);
   if r=4 and Size(A)=a[2] then
    st[7]:=st[7]+1;
    Assert(0,Intersection(A,W)=R and ClosureGroup(b,W) in mx[3]);
   fi;
  od;
  if Size(U)=Size(W) and Length(Set(d))=1 and Minimum(d)>=4 and a[1]=a[2] and Length(mx[1])=Length(mx[2]) then
   st[8]:=st[8]+1;
   Assert(0,ForAll(mx[1],A->Index(A,Intersection(A,D))<>2));
   Assert(0,ForAll(mx[1],A->A in mx[2]) or (r=4 and ForAny(mx[1],A->Index(A,Intersection(A,D))=4)));
  fi;
 od;
end;;
H5Scan:=function(n,ids,limit,cap)
 local P,i,tt,t,Ms,M,N,D,U,W,R,st,start,cache,G,ab;
 start:=Runtime();st:=List([1..8],i->0);
 for i in ids do
  if Runtime()-start>limit or st[2]>=cap then break;fi;
  P:=SmallGroup(n,i);st[1]:=st[1]+1;
  ab:=AbelianInvariants(P);
  if Length(ab)<3 or Maximum(ab)<4 or Length(ab)>5 then continue;fi;
  R:=Soc2(P);Ms:=Filtered(EvKernelsToC4(P),M->IsSubset(M,R));
  if IsEmpty(Ms) then continue;fi;
  tt:=EvTriples(P);cache:=[[],[]];
  for t in tt[2] do
   N:=t[1];
   if Centralizer(P,N)<>Centre(N) then continue;fi;
   W:=Soc2(N);G:=tt[1]{t[2]};
   for M in Ms do
    if not IsSubset(M,W) or ClosureGroup(M,N)<>P then continue;fi;
    U:=Soc2(M); if not IsSubset(N,U) then continue;fi;
    D:=Intersection(M,N);st[2]:=st[2]+1;
    H5Check(P,M,N,G,D,U,W,R,cache,st);
   od;
  od;
 od;
 Print("order ",n," input ",Length(ids)," stats ",st," CPU ms ",Runtime()-start,"\n");
end;;
if not IsBound(SkipH5) then
 for n5 in [16,32,64] do H5Scan(n5,[1..NumberSmallGroups(n5)],20000,300);od;
 for n5 in [128,256] do H5Scan(n5,Archive2(n5),80000,450);od;
 H5Scan(512,List([0..999],j->1+9973*j),65000,60);
fi;
