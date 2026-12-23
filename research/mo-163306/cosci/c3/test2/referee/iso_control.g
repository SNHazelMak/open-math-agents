# Equal-kernel control: X=A:C4, Y=A:C2 with the square action.
RefIso:=function()
  local A,a,b,X,Y,i,j,k,P,B,M,N,r;
  A:=AbelianGroup([4,4,4,4]);
  a:=IndependentGeneratorsOfAbelianGroup(A);
  b:=GroupHomomorphismByImages(A,A,a,a{[2,3,4,1]});
  X:=SemidirectProduct(Group(b),A);
  Y:=SemidirectProduct(Group(b^2),A);
  P:=DirectProduct(X,X,Y);
  i:=Embedding(P,1); j:=Embedding(P,2); k:=Embedding(P,3);
  r:=Image(Embedding(X,1),b);
  B:=Image(Embedding(X,2));
  M:=ClosureGroup(ClosureGroup(Image(i,B),Image(j)),Image(k));
  N:=ClosureGroup(ClosureGroup(Image(i),Image(j,ClosureGroup(B,r^2))),Image(k,Image(Embedding(Y,2))));
  return [P,M,N,Image(i,r*Image(Embedding(X,2),a[1])),Image(i,r^2)];
end;;
Candidate:=function() return RefIso()[1]; end;;
