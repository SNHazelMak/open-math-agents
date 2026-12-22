SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
Read("evolve/evaluate.g");;
Soc2:=X->Omega(Centre(X),2,1);;
Inv2:=X->Number(AsList(X),x->IsOne(x^2));;
Check2:=function(P,M,N,G,R,U,W,st,n,i)
 local D,Y,y,t,L,v,w,T,A,S,Z,z;
 D:=Intersection(M,N);
 if not IsSubset(D,R) then return; fi;
 st[3]:=st[3]+1;
 Assert(0,Centralizer(U,N)=R and Centralizer(W,M)=R);
 Y:=List(G,Soc2);
 Assert(0,Y=List(G,g->Centralizer(W,g)));
 if Length(Set(Y,Size))<>1 then return;fi;
 st[4]:=st[4]+1;
 if R=W then
  Assert(0,R=U and ForAll(Y,g->g=R));
  st[5]:=st[5]+1;
  return;
 fi;
 if not IsSubset(D,U) then
  st[6]:=st[6]+1;
  t:=First(AsList(N),x->not x^2 in D);
  L:=CommutatorSubgroup(CommutatorSubgroup(U,Group(t)),Group(t));
  Assert(0,Index(W,R)=4 and Index(W,Y[1])=2 and not IsSubset(D,W));
  Assert(0,Size(L)=2 and IsSubset(Intersection(R,DerivedSubgroup(M),DerivedSubgroup(N)),L));
  Assert(0,ForAll(G,g->CommutatorSubgroup(W,g)=L));
  y:=PositionProperty(G,g->IsSubset(g,U));
  w:=First(AsList(W),x->not x in D);
  v:=PositionProperty(G,g->w in Centre(g));
  Assert(0,v<>fail and v<>y and Inv2(G[v])=Inv2(N) and Inv2(G[y])>Inv2(N));
  if st[6]=1 then Print("escape n,id ",n," ",i," inv ",List(G,Inv2),"\n");fi;
  return;
 fi;
 if not IsSubset(D,W) then
  st[7]:=st[7]+1;
  T:=Omega(D,2,1); A:=Soc2(T); S:=Omega(M,2,1); Z:=Soc2(S);
  z:=First(AsList(Z),x->not x in D);w:=First(AsList(W),x->not x in D);
  Assert(0,z<>fail and S=ClosureGroup(T,z) and Omega(N,2,1)=ClosureGroup(T,w));
  y:=PositionProperty(G,g->z in g);
  Assert(0,Y[y]=Intersection(W,D));
  if ForAll(G,g->Inv2(g)>Inv2(N)) then
   Assert(0,ForAll(Y,g->g=R) and Index(W,R)=2 and Index(U,R)=2);
  fi;
  if st[7]=1 then Print("escape W n,id ",n," ",i," inv ",List(G,Inv2),"\n");fi;
 fi;
 if ForAll(G,g->Inv2(g)>Inv2(N)) then st[8]:=st[8]+1;fi;
end;;
Test2:=function(n,ids,limit)
 local i,P,t,Ms,N,M,G,R,W,U,a,st,start,r;
 start:=Runtime();st:=List([1..8],j->0);
 for i in ids do
  if Runtime()-start>limit then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);
  else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  st[1]:=st[1]+1;
  a:=AbelianInvariants(P);
  if Length(a)<3 or not ForAny(a,x->x mod 4=0) or IsAbelian(P) then continue;fi;
  R:=Soc2(P);
  Ms:=Filtered(EvKernelsToC4(P),M->IsSubset(M,R));
  if IsEmpty(Ms) then continue;fi;
  t:=EvTriples(P);
  for r in t[2] do
   N:=r[1];if IsAbelian(N) or not IsSubset(N,R) then continue;fi;
   if not ForAny(Ms,M->ClosureGroup(M,N)=P and IdGroup(M)=IdGroup(N)) then continue;fi;
   if Centralizer(P,N)<>Centre(N) then continue;fi;
   G:=t[1]{r[2]};W:=Soc2(N);
   for M in Ms do
    if ClosureGroup(M,N)=P and IdGroup(M)=IdGroup(N) then
     st[2]:=st[2]+1;U:=Soc2(M);
     Check2(P,M,N,G,R,U,W,st,n,i);
    fi;
   od;
  od;
 od;
 Print("n=",n," input=",Length(ids)," visited,eligible,base,equal,common,escapeU,onlyW,allOutside ",st," cpu-ms ",Runtime()-start,"\n");
end;;
Archive2:=function(n)
 local paths,l,ids,p,s;
 if n=256 then paths:=["search/out/pair_8_w0.txt","search/out/pair_8_w1.txt"];
 else paths:=["search/out/pairs_small.txt"];fi;
 ids:=[];
 for p in paths do
  for l in SplitString(StringFile(p),"\n") do
   if StartsWith(l,Concatenation("PAIR ",String(Log2Int(n))," ")) then
    s:=SplitString(l," ");Add(ids,Int(s[3]));
   fi;
  od;
 od;
 return Set(ids);
end;;
if not IsBound(SkipVerify2) then
 for n2 in [16,32,64,128] do Test2(n2,[1..NumberSmallGroups(n2)],110000);od;
 Test2(256,Archive2(256),170000);
 Test2(512,Concatenation([[128,560],[256,1736],[256,3755]],List([0..5175],j->1+2027*j)),90000);
fi;
