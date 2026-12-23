SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Y91:=AbelianGroup(IsPcGroup,[4,4,2,2]);;
base91:=MinimalGeneratingSet(Y91);;
t91:=Filtered(base91,x->Order(x)=4)[1];;
d91:=Filtered(base91,x->Order(x)=4)[2];;
e91:=Filtered(base91,x->Order(x)=2)[1];;
f91:=Filtered(base91,x->Order(x)=2)[2];;
b91:=[t91,d91,e91,f91];;
V91:=Group(List([[t91,d91*e91,e91,f91*d91^2],[t91,d91*f91,e91*d91^2,f91]],
  u->GroupHomomorphismByImages(Y91,Y91,b91,u)));;
P91:=SemidirectProduct(V91,Y91);;
N91:=Image(Embedding(P91,2));;
D91:=Image(Embedding(P91,2),Group(d91,e91,f91));;
M91:=ClosureGroup(D91,Image(Embedding(P91,1)));;
d91:=Image(Embedding(P91,2),d91);;
Gs91:=List(Filtered(AsList(Image(Embedding(P91,1))),v->v<>One(P91)),v->ClosureGroup(N91,v));;
Print("P, V, kernel types, H=Q: ",[Size(P91),Size(V91),IdGroup(N91),IdGroup(M91),Size(DerivedSubgroup(M91))],"\n");
C91:=fail;;
for G91 in Gs91 do
  C91:=DerivedSubgroup(G91);;
  Print("[id, |C|, C<=D[2], d^2 in C, |E0|] ",[IdGroup(G91),Size(C91),
    IsSubgroup(D91,C91) and Exponent(C91)=2,d91^2 in C91,Number(AsList(G91),x->x^2 in C91)],"\n");
od;
Print("REMARK DONE\n");
test31:=function()
  local t,d,e,f,Y,V,A,x,y,b,ay,P,G,i,j,N,D,M,Z,U,v;
  Y:=Y91; t:=t91; d:=b91[2]; e:=e91; f:=f91;
  V:=Group(GroupHomomorphismByImages(Y,Y,b91,[t,d*e,e,f]));
  A:=SemidirectProduct(V,Y);
  x:=Image(Embedding(A,1),GeneratorsOfGroup(V)[1]);
  b:=List(b91,w->Image(Embedding(A,2),w));
  t:=b[1]; d:=b[2]; e:=b[3]; f:=b[4];
  ay:=GroupHomomorphismByImages(A,A,Concatenation(b,[x]),[t,d*f,e,f,x*d^2*e*f]);
  P:=SemidirectProduct(Group(ay),A);
  i:=Embedding(P,2); y:=Image(Embedding(P,1),ay);
  x:=Image(i,x); d:=Image(i,d); e:=Image(i,e); f:=Image(i,f);
  N:=Image(i,Group(b)); D:=Group(d,e,f); M:=Group(d,e,f,x,y);
  v:=[x,y,x*y*d];
  G:=List(v,w->ClosureGroup(N,w));
  U:=Iterated(List(G,DerivedSubgroup),ClosureGroup);
  Print("L31 [P, kernel IDs, quotients, exterior orders, G IDs, |X|, |join C|] ",
     [Size(P),List([M,N],IdGroup),List([P/M,P/N],AbelianInvariants),List(v,Order),List(G,IdGroup),
      Size(DerivedSubgroup(P)),Size(U)],"\n");
end;;
test31();;
test6:=function()
  local b,p,q,E,c;
  b:=IdentityMat(5,GF(2)); p:=NullMat(5,5,GF(2)); q:=NullMat(5,5,GF(2));
  p[1]:=b[2]; p[3]:=b[4]; q[1]:=b[3]; q[2]:=b[4];
  for c in [b[5],b[1]+b[5]] do
    E:=[b[2],b[3],b[4],c];
    Print("L6 [w outside E, pw nonfixed, dim S] ",[RankMat(Concatenation(E,[b[1]]))=5,
          not IsZero(b[1]*p*q),RankMat(Concatenation(E*p,E*q))],"\n");
  od;
end;;
test6();;
Print("CONTROLS DONE\n");
QUIT;
