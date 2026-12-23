SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
H5Ranks:=function(n)
 local X,F,G,i,j,k,m,st,v,d,a,b,c,T,C,ex;
 X:=GF(2);F:=IdentityMat(n,X);
 G:=List(Tuples(Elements(X),n-3),v->Concatenation([Zero(X),Zero(X),One(X)],v));
 st:=[0,0,0];
 for i in [1..Length(G)] do
  for j in [i..Length(G)] do
   for k in [j..Length(G)] do
    a:=TransposedMat([G[i]])*[F[1]];
    b:=TransposedMat([G[j]])*[F[2]];
    c:=TransposedMat([G[k]])*[F[1]+F[2]];
    T:=(F+a)*(F+b)*(F+c);m:=RankMat(T-F);
    Assert(0,T=F+a+b+c and T*T=F);
    Assert(0,m+1=RankMat(G{[i,j,k]}));
    st[m+1]:=st[m+1]+1;
   od;
  od;
 od;
 Print("H5.7 dimension ",n," sorted triples at product ranks 0,1,2 ",st,"\n");
end;;
for n5 in [4..9] do H5Ranks(n5);od;

H5Axes:=function()
 local X,T,H,K,E,F,C,Y,a,g;
 X:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));
 K:=Centre(X);
 E:=Filtered(AllSubgroups(X),g->IsElementaryAbelian(g) and Size(g)=16);
 Assert(0,Length(E)=2 and Intersection(E)=K and ForAll(E,g->IsNormal(X,g)));
 for T in E do
  for g in Difference(AsList(X),AsList(T)) do
   Assert(0,Centralizer(T,g)=K);
   if Order(g)=2 then
    Assert(0,ForAll(AsList(T),a->(Order(g*a)=2)=(a in K)));
   fi;
  od;
 od;
 Assert(0,Size(DerivedSubgroup(X))=4);
 Print("H5.4a local axes ",List(E,Size)," intersection ",Size(K)," derived ",Size(DerivedSubgroup(X)),"\n");
end;;
H5Axes();
