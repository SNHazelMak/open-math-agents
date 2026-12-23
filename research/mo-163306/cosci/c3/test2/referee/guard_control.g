# Countercontrol for dropping a(M)=1 from the t^4 in U(M) inference.
RefGuardMark:=function()
  local A,S,a,z,b,s,P,M,N,t;
  A:=AbelianGroup([4,4,4,4]);
  a:=IndependentGeneratorsOfAbelianGroup(A);
  b:=GroupHomomorphismByImages(A,A,a,a{[2,3,4,1]});
  S:=SemidirectProduct(Group(b),A);
  P:=DirectProduct(S,CyclicGroup(4),CyclicGroup(2));
  z:=Image(Embedding(P,2),MinimalGeneratingSet(Source(Embedding(P,2)))[1]);
  s:=Image(Embedding(P,1),Image(Embedding(S,1),b));
  a:=List(a,x->Image(Embedding(P,1),Image(Embedding(S,2),x)));
  M:=ClosureGroup(ClosureGroup(Image(Embedding(P,2)),Image(Embedding(P,3))),a);
  N:=ClosureGroup(Image(Embedding(P,1)),z^2);
  t:=s*a[1];
  return [P,M,N,t];
end;;
Candidate:=function() return RefGuardMark()[1]; end;;
