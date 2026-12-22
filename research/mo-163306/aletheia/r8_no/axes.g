SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
started8:=NanosecondsSinceEpoch();;
Axis8:=function(P,s)
 local H,B,K,X,Y,D,L,h,f,Q,F,J,T,u,v,xy,n,Z,e,hom,a;
 H:=DerivedSubgroup(P); B:=FrattiniSubgroup(H);
 if RankPGroup(H)=2 and IsSubgroup(B,CommutatorSubgroup(H,P)) then
   s[1]:=s[1]+1;
   hom:=NaturalHomomorphismByNormalSubgroup(P,B); Q:=Image(hom);
   Assert(0,Index(Q,Centre(Q))>=8 and IsElementaryAbelian(Q/Centre(Q)));
 fi;
 if RankPGroup(P)<>2 or Size(P)<16 then return; fi;
 F:=P; K:=FrattiniSubgroup(F);
 if not IsCyclic(K) then return; fi;
 e:=Exponent(P); s[2]:=s[2]+1;
 Assert(0,Size(K)=e/2 and e>=8);
 if IsSubgroup(FrattiniSubgroup(K),H) then
   s[3]:=s[3]+1;
   Assert(0,Number(AsList(RightTransversal(F,K)),h->h^2 in FrattiniSubgroup(K))=2);
   Assert(0,ForAll(Elements(F),h->not h^2 in FrattiniSubgroup(K) or h^(e/2)=One(F)));
 fi;
 for u in Filtered(Elements(F),u->Order(u)=2 and u in Centre(F) and not u in K) do
   J:=Group(u); s[4]:=s[4]+1;
   Assert(0,IsCyclic(F/J) and IsAbelian(F) and AbelianInvariants(F)=[2,e]);
 od;
end;;
ControlAxis8:=function()
 local e,q,A,g,f,j,C,k,t,a,Q,n,X,x,h,b,H,F,J,B,K,act,u,v,T,Y,Z,c,r;
 for e in [8,16,32] do
   A:=AbelianGroup(IsPcGroup,[e,2]); g:=IndependentGeneratorsOfAbelianGroup(A);
   f:=First(g,g->Order(g)=e); j:=First(g,g->Order(g)=2);
   C:=CyclicGroup(IsPcGroup,4); k:=MinimalGeneratingSet(C);
   n:=0;
   for q in Filtered([1..e-1],q->q^4 mod e=1) do
     a:=GroupHomomorphismByImages(A,A,[f,j],[f^q,j]);
     act:=GroupHomomorphismByImages(C,Group(a),k,[a]); Q:=SemidirectProduct(C,act,A);
     t:=Image(Embedding(Q,1),k[1]); H:=Image(Embedding(Q,2)); n:=n+1;
     Assert(0,t^4=One(Q) and IsSubgroup(FrattiniSubgroup(H),CommutatorSubgroup(H,Q)));
     if e=8 and q mod 4=3 then
       Assert(0,Order(a)=2 and ForAll(Elements(H),u->u*u^t*u^(t^2)*u^(t^3)=One(Q)));
     fi;
   od;
   X:=AbelianGroup(IsPcGroup,[e,e,2]);
   g:=SortedList(IndependentGeneratorsOfAbelianGroup(X),{a,b}->Order(a)>Order(b));
   h:=g[1]; f:=g[2]; b:=g[3]; H:=Group(h,b); F:=Group(f,h^(e/2)); J:=Intersection(H,F);
   K:=FrattiniSubgroup(F); B:=FrattiniSubgroup(H);
   Assert(0,Size(J)=2 and IsTrivial(Intersection(K,J)) and IsCyclic(F/J));
   Y:=ClosureGroup(K,B); Z:=ClosureGroup(K,Omega(H,2,1));
   Assert(0,AbelianInvariants(Y)=[e/2,e/2] and Size(Agemo(Z,2,1))<Size(Agemo(Y,2,1)));
   if e>8 then
     Z:=ClosureGroup(K,Omega(H,2,2));
     Assert(0,Size(Agemo(Z,2,2))<Size(Agemo(Y,2,2)));
   fi;
   X:=AbelianGroup(IsPcGroup,[e,e/2,2,2]);
   g:=SortedList(IndependentGeneratorsOfAbelianGroup(X),{a,b}->Order(a)>Order(b));
   H:=Group(g[1],g[3]); F:=Group(g[1]*g[2],g[4]);
   B:=FrattiniSubgroup(H); K:=FrattiniSubgroup(F); Y:=ClosureGroup(B,K);
   Assert(0,Size(Intersection(B,K))=2 and Agemo(Y,2,LogInt(e,2)-2)=Intersection(B,K));
   for h in AsList(RightTransversal(H,B)) do
     if h^2 in FrattiniSubgroup(B) then
       Assert(0,Agemo(ClosureGroup(Y,h),2,LogInt(e,2)-2)=Intersection(B,K));
     fi;
   od;
   Print("exponent ",e," automorphisms ",n," paired axes passed\n");
 od;
end;;
BatchAxis8:=function(n,ids)
 local i,P,s,j;
 s:=[0,0,0,0]; j:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-started8>260000000000 then Print("time cap ",n," ",i,"\n"); break; fi;
   P:=SmallGroup(n,i); j:=j+1; Axis8(P,s);
 od;
 Print("order ",n," IDs ",j," ",s,"\n");
end;;
Print("centralDerivedPlane cyclicPhi scalarSquare primitiveAxis\n");
ControlAxis8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..256],i->1+9*i);
 elif n=256 then ids:=List([0..210],i->1+251*i);
 else ids:=Union(List([0..200],i->1+51001*i),[3,8,9,91,104,106]); fi;
 BatchAxis8(n,ids);
od;
Print("axes complete\n");
QUIT;
