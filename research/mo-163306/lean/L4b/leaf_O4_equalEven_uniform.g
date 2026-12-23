# Run from research/mo-163306. Local controls for the uniform draft.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;
Read("lean/L4b/yes_leaf_O4_equalEven/extension.g");;

EE4CD:=function(P,st)
 local p,m,D,d,E,X,H,Q,Y,T,qs;
 p:=Polar4(P);m:=CD4(p,P);H:=Sub4(p,m.H);
 for D in NormalSubgroups(P) do
  d:=CD4(p,D);
  if m.m<>d.m or d.H=m.H then continue;fi;
  X:=Sub4(p,d.H);E:=Sub4(p,d.K);
  qs:=Filtered(List(m.mem,x->Sub4(p,x)),IsAbelian);
  for Q in qs do
   if IsSubgroup(X,Q) then continue;fi;
   Y:=Centralizer(X,Q);T:=ClosureGroup(X,Q);
   st[1]:=st[1]+1;
   Assert(0,ClosureGroup(E,Y)=Centralizer(X,Intersection(X,Q)));
   Assert(0,Index(T,X)=Index(E,Centralizer(E,Q)));
   if ClosureGroup(E,Y)<>X then st[2]:=st[2]+1;fi;
   if not IsNormal(P,Q) then continue;fi;
   st[3]:=st[3]+1;
   Assert(0,IsAbelian(T/X));
   Assert(0,IsTrivial(CommutatorSubgroup(CommutatorSubgroup(E,T),T)));
  od;
 od;
end;;

EE4Path:=function(k)
 local G,P,X,E,n,g,a,b,i,gs,imgs,emb,f,A,B,Y,Z,T;
 G:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,2),2)));
 a:=First(AsList(G),x->Order(x)=2 and not x in Centre(G));
 b:=First(AsList(G),x->Order(x)=2 and not x in Centralizer(G,a));
 P:=DirectProduct(List([1..k],i->G));emb:=List([1..k],i->Embedding(P,i));
 gs:=Concatenation(List(emb,h->[Image(h,a),Image(h,b)]));
 X:=Subgroup(P,Concatenation(GeneratorsOfGroup(Centre(P)),gs{Difference([1..2*k],[2])}));
 E:=Centre(X);
 imgs:=Concatenation(gs{[3..2*k]},[gs[2],gs[1]]);
 f:=GroupHomomorphismByImages(P,P,gs,imgs);
 Assert(0,IsBijective(f) and Centralizer(P,E)=X);
 A:=E;B:=E;Y:=E;Z:=E;
 for i in [1..k] do
  A:=Image(f,A);B:=PreImage(f,B);
  Y:=ClosureGroup(E,Image(f,Y));Z:=ClosureGroup(E,PreImage(f,Z));
  Assert(0,IsSubgroup(X,A)=(i<k) and IsSubgroup(X,B)=(i<k));
  Assert(0,Size(Y)*Size(Centralizer(P,Y))=Size(P)*Size(Centre(P)));
  Assert(0,Size(Z)*Size(Centralizer(P,Z))=Size(P)*Size(Centre(P)));
 od;
 Assert(0,Image(f^k,ClosureGroup(E,B))=ClosureGroup(E,A));
 Assert(0,Index(E,Centralizer(E,B))=Index(ClosureGroup(X,A),X));
 Assert(0,IsTrivial(CommutatorSubgroup(CommutatorSubgroup(E,A),A)));
 Assert(0,IsTrivial(CommutatorSubgroup(CommutatorSubgroup(E,B),B)));
 Print("paired first exit ",k," [|P|, index] ",[Size(P),Index(ClosureGroup(X,A),X)],"\n");
end;;

EE4Abelian:=function()
 local G,A,S,g,b,st,d,fix,V,sq,T,v,w,aut;
 st:=[0,0,0,0];
 for A in [[8],[4,2],[2,2,2]] do
  G:=AbelianGroup(IsPcGroup,A);S:=SylowSubgroup(AutomorphismGroup(G),2);
  Assert(0,Exponent(S)<=4 and Exponent(FrattiniSubgroup(S))<=2);
  for g in Filtered(AsList(S),x->Order(x)=4) do
   Assert(0,Centralizer(S,g)=Group(g));
   Assert(0,Size(Filtered(AsList(G),x->Image(g,x)=x))=2);
   st[1]:=st[1]+1;
  od;
 od;
 for A in [[2,2,2,2],[4,2,2],[4,4],[8,2],[8],[4,2],[2,2,2]] do
  G:=AbelianGroup(IsPcGroup,A);S:=SylowSubgroup(AutomorphismGroup(G),2);
  for g in Filtered(AsList(S),x->Order(x)=4) do
   d:=x->x^-1*Image(g,x);
   fix:=Subgroup(G,Filtered(AsList(G),x->IsOne(d(x))));
   V:=Subgroup(G,Set(AsList(G),d));
   sq:=Subgroup(G,Set(AsList(G),x->x^-1*Image(g^2,x)));
   if Size(V)<>8 or Size(sq)<4 then continue;fi;
   st[2]:=st[2]+1;
   Assert(0,Size(sq)=4 and IsElementaryAbelian(sq));
   Assert(0,not IsSubgroup(fix,sq) and Index(G,ClosureGroup(fix,V))=2);
   Assert(0,ForAny(AsList(G),x->not IsOne(d(d(d(x))))));
   for b in AsList(Centralizer(S,g)) do
    if IsOne(b) or not ForAll(AsList(fix),x->Image(b,x)=x) or
       not ForAll(AsList(G),x->x^-1*Image(b,x) in fix) then continue;fi;
    Assert(0,Size(Set(AsList(G),x->x^-1*Image(b,x)))=2);st[3]:=st[3]+1;
   od;
   if not IsElementaryAbelian(G) then st[4]:=st[4]+1;fi;
  od;
 od;
 Print("[order-four on 8,tight actions,kernel lines,non-elementary tight] ",st,"\n");
end;;

EE4Near:=function()
 local b,g,X,H,J,B,C,I,R,U,p,q,d,t,l,z,r,a,V,T,L,planes,tests,h,k,c,n,line;
 b:=EETwist(EEAction(0,2,0,0,[2,3]),[3,2,0],
      [2,71,9,2,2,163,115,19,82,44,0,224,68,1,4]);
 g:=b[4];X:=Group(g{[6..13]});
 H:=ClosureGroup(X,Group(g[3],g[4]));J:=ClosureGroup(X,Group(g[1]^2,g[5]));
 B:=Centre(H);C:=Centre(J);I:=Intersection(B,C);
 U:=Centre(b[2]);R:=Centre(b[1]);
 d:=g[2];t:=g[1];l:=g[5];p:=g[7];q:=g[6];
 V:=x->Comm(x,d);T:=x->Comm(x,t);L:=x->Comm(x,l);
 z:=T(g[11]);r:=V(g[10]);
 Assert(0,Size(I)=2*Size(U) and U=ClosureGroup(R,g[11]));
 Assert(0,not IsOne(z) and z=r and T(p)*p^2 in Difference(AsList(U),AsList(R)));
 Assert(0,not T(q)*q^2 in U and V(p) in R and not V(q) in R);
 Assert(0,not L(p) in Group(z) and Comm(d,t) in X);
 Assert(0,ForAll(AsList(B),x->T(V(x))=V(T(x)) and T(x) in I and V(x) in U));
 Assert(0,ForAll(AsList(C),x->T(x) in I and V(x) in I));
 planes:=List([d,d*l],h->Intersection(R,Group(Set(AsList(B),x->x*x^h))));
 Assert(0,Size(Intersection(planes))<4);
 tests:=0;
 for c in AsList(B) do
  for h in AsList(B) do
   if not IsOne(h^2) or c^2<>L(h) or not V(c) in R then continue;fi;
   tests:=tests+1;
   Assert(0,c*c^l in Group(L(p)));
  od;
 od;
 Print("candidate 6 [eligible norm inputs, norm sizes in R, intersection] ",
       [tests,List(planes,Size),Size(Intersection(planes))],"\n");
end;;

EE4Run:=function()
 local n,i,P,st;
 st:=[0,0,0];
 for n in [8,16,32,64,128] do
  for i in [1..NumberSmallGroups(n)] do
   if (n=64 and i mod 5<>0) or (n=128 and i mod 163<>0) then continue;fi;
   P:=SmallGroup(n,i);
   if not IsAbelian(P) then EE4CD(P,st);fi;
  od;
 od;
 EE4CD(Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2))),st);
 Print("[abelian escapes,noncentral interior,normal escapes] ",st,"\n");
 for n in [2,3,4] do EE4Path(n);od;
 EE4Abelian();EE4Near();
end;;
EE4Run();
QUIT;
