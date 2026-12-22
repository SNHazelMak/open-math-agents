Quick1:=true;;
Read("cosci/c2/gen1/metric.g");;
S1Z:=X->Omega(Centre(X),2,1);;
Cent1:=function(P,M,N,G)
 local U,W,R,T,V,L,out,H,Q,z,x,m,r,d,i,A,ds;
 U:=S1Z(M);W:=S1Z(N);R:=S1Z(P);
 T:=List(G,S1Z);V:=Set(T,Size);
 if not IsSubset(M,R) or not IsSubset(N,R) or Centralizer(P,N)<>Centre(N) then return fail;fi;
 m:=Log2Int(Index(W,R));r:=Log2Int(Size(R));ds:=List(T,t->Log2Int(Index(W,t)));
 H:=Intersection(M,N);
 if Length(V)<>1 then return [m,r,ds,"unequal"];fi;
 d:=ds[1];
 if d=0 then return [m,r,ds,"common"];fi;
 if not IsSubset(H,U) then
  x:=First(AsList(N),x->not x^2 in H);
  z:=CommutatorSubgroup(CommutatorSubgroup(U,Group(x)),Group(x));
  if m<>2 or d<>1 or IsSubset(H,W) or Size(z)<>2 or not IsSubset(Intersection(DerivedSubgroup(M),DerivedSubgroup(N)),z) or not ForAll(G,Y->CommutatorSubgroup(W,Y)=z) then Error("outside U");fi;
 fi;
 return [m,r,ds,IsSubset(H,U),IsSubset(H,W),List([M,N,G[1],G[2],G[3]],X->Size(Intersection(S1Z(X),DerivedSubgroup(X))))];
end;;
for m1 in [B1,A1,A2] do Print("control ",Cent1(m1[1],m1[2],m1[3],OurG(m1)),"\n");od;
Check1:=function(ids)
local i,p,t,Ms,r,N,M,g,s,a,stat,v,st;
 st:=Runtime();stat:=[]; v:=0;
 for i in ids do
 if Runtime()-st>90000 then break;fi;
 p:=SmallGroup(128,i);v:=v+1;
 if Length(AbelianInvariants(p))<3 or not ForAny(AbelianInvariants(p),x->x mod 4=0) then continue;fi;
 Ms:=EvKernelsToC4(p);t:=EvTriples(p);
 for r in t[2] do
  N:=r[1]; if IsAbelian(N) or Centralizer(p,N)<>Centre(N) then continue;fi;
  g:=t[1]{r[2]};
  for M in Ms do
   if IdGroup(M)=IdGroup(N) and ClosureGroup(M,N)=p then
    s:=Cent1(p,M,N,g); if s<>fail then Add(stat,s);fi;
   fi;
  od;
 od;
 od;
 Print("visited ",v+3," stats ",Collected(stat),"\n");
end;;
Check1([1..2328]);
