Skip1:=true;;
Read("cosci/c2/gen1/check.g");;
CDtest:=function(G)
 local Z,T,x,T0,U,C,a,S,Y,i,P,Q,U0,mins;
 Z:=Centre(G); T:=[G]; 
 for x in RightTransversal(G,Z) do
  C:=Centralizer(G,x);
  if C<>G then
   T0:=ShallowCopy(T);
   for U in T0 do
    if not IsSubset(C,U) then AddSet(T,Intersection(C,U)); fi;
   od;
  fi;
 od;
 P:=List(T,U->[Log2Int(Size(U)),Log2Int(Size(Centralizer(G,U)))]);
 Q:=List([0..10],i->Maximum(List(P,x->i*x[1]+10*x[2])));
 mins:=Filtered([1..Length(P)],i->10*Sum(P[i])=Q[11]);
 return [Q,Intersection(T{mins}),Length(T)];
end;;
CupTest:=function(X)
 local A,B,F,S,C,T,Y,p,d,e,L,K,U,ni,nb,m,n,i,v,r,V,R,f,z,w,G;
 F:=FrattiniSubgroup(X); S:=ClosureGroup(CommutatorSubgroup(F,X),FrattiniSubgroup(F));
 p:=NaturalHomomorphismByNormalSubgroup(X,S); Y:=Image(p); K:=Image(p,F);
 d:=RankPGroup(Y);
 U:=NaturalHomomorphismByNormalSubgroup(Y,K); 
 V:=List(AsList(Image(U)),x->PreImagesRepresentative(U,x));
 R:=List(V,x->List(ExponentsOfPcElement(Pcgs(Image(U)),Image(U,x)),i->i*Z(2)));
 L:=List(V,x->List(ExponentsOfPcElement(Pcgs(K),x^2),i->i*Z(2)));
 m:=RankMat(L); T:=[];
 for f in R do
  if IsZero(f) then continue; fi;
  C:=List([1..Length(R)],i->(R[i]*f)*R[i]);
  r:=RankMat(List([1..Length(R)],i->Concatenation(L[i],C[i])))-m;
  z:=RankMat(List([1..Length(R)],i->Concatenation(L[i],[R[i]*f])))-m;
  if IsBound(CheckRanks) then
   G:=PreImage(p,PreImage(U,Subgroup(Image(U),List(Filtered([1..Length(R)],i->IsZero(R[i]*f)),i->Image(U,V[i])))));
   Assert(0,RankPGroup(G)=2*d-r-1);
  fi;
  Add(T,[z,r]);
 od;
 return Collected(T);
end;;
if not IsBound(Quick1) then
for m1 in [B1,A1,A2] do
 for G1 in Concatenation(m1{[2,3]},OurG(m1)) do
  Print("cup ",CupTest(G1),"\n");
 od;
od;
Print("visited 3\n");
fi;
