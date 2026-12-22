OnlyCert:=true;;
Read("cosci/c1/test1/cert.g");;
H4Pair:=function(U,W,u,w,iso)
 local D,s,t,L,r,K1,K2,V,p,q;
 D:=DirectProduct(U,W); s:=Embedding(D,1); t:=Embedding(D,2);
 L:=List(Pcgs(U),x->Image(s,x)*Image(t,PreImagesRepresentative(w,Image(iso,Image(u,x)))));
 Append(L,List(Pcgs(Kernel(w)),x->Image(t,x)));
 V:=Subgroup(D,L); p:=RestrictedMapping(Projection(D,1),V);q:=RestrictedMapping(Projection(D,2),V);
 K1:=Kernel(p);K2:=Kernel(q);
 Assert(0,Size(V)=2*Size(U) and Size(Image(p))=Size(U) and Size(Image(q))=Size(W));
 Assert(0,Size(K1)=2 and Size(K2)=2 and K1<>K2 and IsSubgroup(Centre(V),K1) and IsSubgroup(Centre(V),K2));
 Assert(0,ForAll(Pcgs(V),x->Image(iso,Image(u,Image(p,x)))=Image(w,Image(q,x))));
 return V;
end;;
H4Actual:=function(Y)
 local Z,pair,s,t,U,W,F,u,w,iso,ds,ps,wt,phi,cz,d0,g,B;
 Z:=Filtered(Elements(Centre(Y)),x->Order(x)=2);
 for pair in Combinations(Z,2) do
  s:=NaturalHomomorphismByNormalSubgroup(Y,Subgroup(Y,[pair[1]]));
  t:=NaturalHomomorphismByNormalSubgroup(Y,Subgroup(Y,[pair[2]]));
  U:=Image(s);W:=Image(t);
  if EvIso(U,W) then continue;fi;
  u:=NaturalHomomorphismByNormalSubgroup(U,Image(s,Kernel(t)));
  w:=NaturalHomomorphismByNormalSubgroup(W,Image(t,Kernel(s)));
  Assert(0,EvInv(Image(u))=EvInv(Image(w)) and EvIso(Image(u),Image(w)));
  ps:=AsList(Pcgs(Y));
  iso:=GroupHomomorphismByImages(Image(u),Image(w),List(ps,x->Image(u,Image(s,x))),List(ps,x->Image(w,Image(t,x))));
  Assert(0,iso<>fail and IsBijective(iso));
  F:=H4Pair(U,W,u,w,iso);
  ds:=DirectProduct(U,W);
  phi:=GroupHomomorphismByImages(Y,F,ps,List(ps,x->Image(Embedding(Parent(F),1),Image(s,x))*Image(Embedding(Parent(F),2),Image(t,x))));
  Assert(0,phi<>fail and IsBijective(phi));
  if IsSubgroup(DerivedSubgroup(Y),Kernel(s)) and IsSubgroup(DerivedSubgroup(Y),Kernel(t)) then
   Assert(0,Size(DerivedSubgroup(F))=2*Size(DerivedSubgroup(U)) and IsSubgroup(DerivedSubgroup(U),Kernel(u)) and IsSubgroup(DerivedSubgroup(W),Kernel(w)));
  fi;
  return true;
 od;
 return false;
end;;
H4SatCheck:=function(P)
 local J,L,proj,groups,X,Z,k,ns,b,n,A;
 J:=DerivedSubgroup(P); if Size(J)=1 then return 0;fi;
 L:=ClosureGroup(FrattiniSubgroup(J),CommutatorSubgroup(J,P));
 Assert(0,L<>J); n:=0;
 groups:=Concatenation([P],MaximalSubgroups(P));
 for X in groups do
  for Z in [DerivedSubgroup(X),H4R(X),FrattiniSubgroup(DerivedSubgroup(X)),Agemo(X,2,2)] do
   k:=Intersection(J,Z);
   Assert(0,IsNormal(P,k) and ((ClosureGroup(k,L)=J)=(k=J)));n:=n+1;
  od;
 od;
 return n;
end;;
for y4 in [16,32,64,128,256,512] do
 count4:=0;;sat4:=0;; idx4:=0;;
 for idx4 in [1..Minimum(100,NumberSmallGroups(y4))] do
  yy4:=SmallGroup(y4,idx4);
  if H4Actual(yy4) then count4:=count4+1;fi;
  sat4:=sat4+H4SatCheck(yy4);
  if count4>=10 then break;fi;
 od;
 Print("order ",y4," groups ",idx4," unequal pairs rebuilt ",count4," saturation checks ",sat4,"\n");
od;
QUIT;
