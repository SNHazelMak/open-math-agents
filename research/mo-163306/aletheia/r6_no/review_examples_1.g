SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check6:=function(ok,msg) if not ok then Error(msg); fi;end;;
Sq6:=FrattiniSubgroup;;
RadTest6:=function(G,K)
 local A,S,C,R,Y;
 A:=DerivedSubgroup(G); S:=Sq6(A);
 Check6(IsAbelian(A) and IsElementaryAbelian(S) and IsSubset(Centre(G),S),"square form");
 C:=GeneratorsOfGroup(G);
 R:=Filtered(AsList(G),x->ForAll(C,y->Comm(x,y)^2 in K));
 Check6(Size(Group(R))=Length(R),"radical subgroup");
 Y:=Group(Filtered(AsList(A),x->x^2 in K));
 Check6(Length(R)=Size(Centre(FactorGroup(G,Y)))*Size(Y),"radical as central preimage");
 return LogInt(Size(G)/Length(R),2);
end;;
Model6:=function(B)
 local A,r,s,W,i,j,k,l,x,y,t,D,M,N,P,H,F,T,R,X,omH,omF,u,G,c,S,L,U,q,p,forms,res;
 A:=DihedralGroup(16); r:=First(A,g->Order(g)=8); s:=First(A,g->not g in Group(r));
 W:=DirectProduct(A,A,CyclicGroup(4),B); i:=Embedding(W,1); j:=Embedding(W,2); k:=Embedding(W,3); l:=Embedding(W,4);
 x:=Image(i,r); y:=Image(j,s); t:=Image(i,s)*Image(j,r)*Image(k,GeneratorsOfGroup(Source(k))[1]);
 D:=ClosureGroup(Image(l),Group(x^2,Image(j,r^2)));
 M:=ClosureGroup(D,Group(x,y)); N:=ClosureGroup(D,t); P:=ClosureGroup(M,N);
 if Size(M)<=256 then Print("small kernel IDs=",List([M,N],IdGroup),"\n");fi;
 Check6(Intersection(M,N)=D and IsNormal(P,M) and IsNormal(P,N) and Index(P,M)=4 and Index(P,N)=4 and not t^2 in M,"marking");
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); T:=Sq6(H); R:=ClosureGroup(H,F); X:=DerivedSubgroup(P);
 Check6(T=Sq6(F) and Sq6(R)=T and IsSubset(T,CommutatorSubgroup(X,R)) and Index(X,R)=4,"Frattini");
 omH:=Omega(H,2); omF:=Omega(F,2);
 Check6(Intersection(omH,omF)=T and IsSubset(ClosureGroup(omH,omF),CommutatorSubgroup(X,P)) and IsSubset(T,DerivedSubgroup(X)),"third terms");
 res:=[];
 for u in [x,y,x*y] do
   G:=ClosureGroup(N,u); c:=Comm(u,t); L:=DerivedSubgroup(G); S:=Sq6(L); U:=CommutatorSubgroup(L,G);
   Check6(S=ClosureGroup(T,c^2) and Index(S,T)=2 and IsElementaryAbelian(S) and IsSubset(Centre(G),S) and IsAbelian(L) and IsElementaryAbelian(U),"Sigma properties");
   Check6(ForAll(GeneratorsOfGroup(D),d->Comm(u*d,t)^2/c^2 in T),"lift");
   p:=Comm(u^2,t); q:=Comm(c,u);
   Check6(p in omF and q in omH and p=c^2*q and (not q in T or IsSubset(S,U)),"components");
   if not p in T and not q in T then Check6(not IsSubset(S,U),"split"); fi;
   forms:=SortedList(List(MaximalSubgroups(S),K->RadTest6(G,K)));
   Add(res,[Size(L),Size(U),not p in T,not q in T,IsSubset(S,U),forms]);
 od;
 Check6(Comm(x*y,t)^2/(Comm(x,t)^2*Comm(y,t)^2) in T,"linearity");
 Print("P=",Size(P)," |H|=",Size(H)," |F|=",Size(F)," |T|=",Size(T)," abelianizations M,N=",List([M,N],AbelianInvariants)," data=",res,"\n");
end;;
Model6(CyclicGroup(1));;
Model6(DihedralGroup(16));;
A6:=DihedralGroup(16);; B6:=DirectProduct(A6,A6);;
Print("D16^2 scalar ranks=",SortedList(List(MaximalSubgroups(Sq6(DerivedSubgroup(B6))),K->RadTest6(B6,K))),"\n");
C6:=FactorGroup(B6,Group(Product([1,2],i->Image(Embedding(B6,i),GeneratorsOfGroup(Centre(A6))[1]))));;
Print("central product order=",Size(C6)," rank=",RadTest6(C6,TrivialSubgroup(C6)),"\n");
G6:=DirectProduct(C6,A6);; S6:=Sq6(DerivedSubgroup(G6));; T6:=Image(Embedding(G6,1),Sq6(DerivedSubgroup(C6)));;
Print("high-rank control ",Size(G6)," T rank=",RadTest6(G6,T6)," other ranks=",SortedList(List(Filtered(MaximalSubgroups(S6),K->K<>T6),K->RadTest6(G6,K))),"\n");
G6:=DirectProduct(A6,CyclicGroup(4));;
r6:=Image(Embedding(G6,1),First(A6,g->Order(g)=8));;
s6:=Image(Embedding(G6,1),First(A6,g->not Image(Embedding(G6,1),g) in Group(r6)));;
z6:=GeneratorsOfGroup(Image(Embedding(G6,2)))[1];;
D6:=Group(r6);; N6:=Group(r6,z6*s6);; Q6:=Centralizer(G6,DerivedSubgroup(G6));;
Print("intrinsic Q control ",Size(G6)," quotient=",AbelianInvariants(FactorGroup(G6,D6))," Q contains D=",IsSubset(Q6,D6)," Q index=",Index(G6,Q6)," sizes Phi(N'),Phi(Q')=",List([N6,Q6],Y->Size(Sq6(DerivedSubgroup(Y)))),"\n");
for n6 in [16,32,64,128,256] do
  stats6:=[0,0];;
  for Y6 in Concatenation(List([1..Minimum(NrSmallGroups(n6),80)],i->SmallGroup(n6,i)),[DihedralGroup(n6),QuaternionGroup(n6)]) do
    for Z6 in MaximalSubgroups(Y6) do
      if not IsCyclic(Z6) then continue;fi;
      Check6((IsCyclic(Y6) and Sq6(Y6)=Z6) or (not IsCyclic(Y6) and Sq6(Y6)=Sq6(Z6)),"cyclic maximal descent");
      if IsCyclic(Y6) then j6:=2;else j6:=1;fi;stats6[j6]:=stats6[j6]+1;
    od;
  od;
  Print("cyclic maximals ",n6," counts noncyclic/cyclic=",stats6,"\n");
od;
QUIT;
